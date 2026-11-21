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

/-! The scalar contradiction of the BC/FS route Rmmppmmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmmpmpmp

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

def facts : List SFact := [Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨689, false, (37989243164583/62750000000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨149, false, (3219038233/6250000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨389, false, (86212428390629/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (117570467/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (6665679427/63001000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (1317979783063/7843750000000)⟩, ⟨134, true, (113473021/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmppmmpmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (6,8,9) true (37989243164583/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 6 8 9 true
              [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((37989243164583/62750000000000))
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
    cap_seed hs (4,1,9) false (3219038233/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((3219038233/6250000000))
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
    cap_seed hs (3,8,9) true (86212428390629/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((86212428390629/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (3,4,5) true (117570467/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((117570467/251000000))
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
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmppmmpmpm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(-1,[39, 789]), (1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 1 3 7 8 9
def clause : Clause := [[(-1,[378, 19]), (-1,[789, 13]), (1,[389, 17]), (-1,[379, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 4 5 9
def clause : Clause := [[(-1,[245, 89]), (-1,[459, 28]), (-1,[259, 48]), (1,[249, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (-1,[569, 28]), (1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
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
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 6 4 5 1 8
def clause : Clause := [[(-1,[145, 68]), (-1,[158, 46]), (1,[148, 56]), (-1,[458, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (-1,[679, 28]), (-1,[279, 68]), (1,[269, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 7 0 6 8 9
def clause : Clause := [[(-1,[68, 279]), (-1,[689, 27]), (-1,[89, 267]), (1,[69, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 8 2 4 5 9
def clause : Clause := [[(-1,[245, 689]), (-1,[459, 268]), (-1,[259, 468]), (1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (-1,[78, 379]), (1,[79, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(-1,[69, 789]), (1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (1,[589, 47]), (-1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 8 9 0 2 5 6
def clause : Clause := [[(-1,[25, 689]), (-1,[256, 89]), (1,[56, 289]), (-1,[26, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,2,7,8,9⟩
def clause : Clause := [[(-1,[267, 689]), (-1,[268, 679]), (1,[269, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (-1,[278, 679]), (1,[279, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(-1,[269, 789]), (1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 7 4 5 1 8
def clause : Clause := [[(-1,[145, 78]), (1,[158, 47]), (-1,[148, 57]), (-1,[458, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 2 6 0 5 1 8
def clause : Clause := [[(-1,[15, 268]), (-1,[158, 26]), (-1,[18, 256]), (1,[58, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 3 6 0 5 1 8
def clause : Clause := [[(-1,[15, 368]), (-1,[158, 36]), (1,[18, 356]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.supportPent (8,4,5,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨2,0,4,5,9⟩
def clause : Clause := [[(-1,[24, 259]), (1,[25, 249]), (-1,[29, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨2,6,7,8,9⟩
def clause : Clause := [[(-1,[267, 289]), (-1,[268, 279]), (1,[269, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨9,2,4,6,8⟩
def clause : Clause := [[(-1,[249, 689]), (-1,[269, 489]), (1,[289, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨9,1,6,7,8⟩
def clause : Clause := [[(-1,[169, 789]), (1,[179, 689]), (-1,[189, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 6 2 3 7 8
def clause : Clause := [[(-1,[237, 68]), (-1,[378, 26]), (1,[278, 36]), (-1,[238, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 4 5 2 6 8 9
def clause : Clause := [[(-1,[268, 459]), (-1,[689, 245]), (1,[289, 456]), (-1,[269, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(-1,[26, 679]), (1,[67, 269]), (-1,[69, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (-1,[78, 679]), (1,[79, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 1 2 6 7 8
def clause : Clause := [[(-1,[267, 18]), (-1,[678, 12]), (1,[278, 16]), (-1,[268, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 0 6 4 1 7 8
def clause : Clause := [[(-1,[147, 68]), (-1,[178, 46]), (-1,[478, 16]), (1,[148, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 9 4 1 7 8
def clause : Clause := [[(-1,[147, 89]), (1,[178, 49]), (-1,[478, 19]), (-1,[148, 79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,7,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [63, 59, 43], ⟨245, true, (145901/500000)⟩⟩, ⟨.polynomial 1, [53, 47, 38], ⟨349, true, (354029/1000000)⟩⟩, ⟨.polynomial 2, [84, 69, 82, 71, 19], ⟨29, true, (243/2500)⟩⟩, ⟨.polynomial 3, [88, 58, 0, 68, 16], ⟨28, true, (97719/1000000)⟩⟩, ⟨.polynomial 4, [88, 61, 86, 65, 15], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [84, 53, 82, 55, 29], ⟨356, true, (9419/62500)⟩⟩, ⟨.polynomial 6, [68, 46, 67, 47, 18], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 7, [60, 48, 58, 51, 14], ⟨148, true, (2268/15625)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (2268/15625)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (9419/62500)⟩, ⟨29, true, (103239/1000000)⟩, ⟨28, true, (97719/1000000)⟩, ⟨29, true, (243/2500)⟩, ⟨349, true, (354029/1000000)⟩, ⟨245, true, (145901/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [87, 43, 80, 58, 28], ⟨357, true, (9419/62500)⟩⟩, ⟨.polynomial 9, [62, 45, 57, 53, 15], ⟨146, true, (173507/1000000)⟩⟩, ⟨.polynomial 10, [6, 55, 77, 75, 18], ⟨38, true, (104741/1000000)⟩⟩, ⟨.polynomial 11, [7, 39, 79, 66, 27], ⟨268, true, (104741/1000000)⟩⟩, ⟨.polynomial 12, [1, 42, 82, 57, 28], ⟨138, true, (122149/1000000)⟩⟩, ⟨.polynomial 13, [8, 51, 82, 74, 34], ⟨129, true, (111489/1000000)⟩⟩, ⟨.polynomial 14, [90, 41, 81, 60, 18], ⟨79, true, (5269/40000)⟩⟩, ⟨.polynomial 15, [79, 42, 70, 61, 19], ⟨279, true, (5269/40000)⟩⟩]
def state1 : List Endpoint := [⟨279, true, (5269/40000)⟩, ⟨79, true, (5269/40000)⟩, ⟨129, true, (111489/1000000)⟩, ⟨138, true, (122149/1000000)⟩, ⟨268, true, (104741/1000000)⟩, ⟨38, true, (104741/1000000)⟩, ⟨146, true, (173507/1000000)⟩, ⟨357, true, (9419/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [43, 95, 61, 88, 62, 87, 34], ⟨378, true, (6177/40000)⟩⟩, ⟨.polynomial 17, [0, 86, 44, 95, 63, 87, 21], ⟨17, true, (1507/15625)⟩⟩, ⟨.polynomial 18, [17, 85, 58, 14, 76, 92, 28], ⟨58, true, (20639/62500)⟩⟩, ⟨.polynomial 19, [78, 86, 53, 15, 77, 87, 38], ⟨269, true, (26869/200000)⟩⟩, ⟨.polynomial 20, [73, 88, 10, 9, 68, 94, 37], ⟨346, true, (114429/1000000)⟩⟩, ⟨.polynomial 21, [99, 80, 69, 104, 98, 81, 36], ⟨16, true, (97733/1000000)⟩⟩, ⟨.polynomial 22, [90, 80, 50, 105, 89, 81, 31], ⟨69, true, (10509/62500)⟩⟩, ⟨.polynomial 23, [73, 104, 96, 89, 101, 82, 48], ⟨126, true, (11561/100000)⟩⟩]
def state2 : List Endpoint := [⟨126, true, (11561/100000)⟩, ⟨69, true, (10509/62500)⟩, ⟨16, true, (97733/1000000)⟩, ⟨346, true, (114429/1000000)⟩, ⟨269, true, (26869/200000)⟩, ⟨58, true, (20639/62500)⟩, ⟨17, true, (1507/15625)⟩, ⟨378, true, (6177/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [77, 4, 72, 85, 3, 10, 37], ⟨146, true, (45829/250000)⟩⟩, ⟨.polynomial 25, [108, 73, 84, 103, 106, 75, 39], ⟨56, true, (138693/1000000)⟩⟩, ⟨.polynomial 26, [101, 13, 94, 79, 100, 74, 50], ⟨468, true, (12023/100000)⟩⟩, ⟨.polynomial 27, [1, 14, 95, 77, 8, 75, 51], ⟨568, true, (36777/250000)⟩⟩, ⟨.polynomial 28, [27, 76, 87, 81, 91, 78, 42], ⟨456, true, (179729/1000000)⟩⟩, ⟨.polynomial 29, [59, 106, 96, 77, 98, 76, 46], ⟨369, true, (131659/1000000)⟩⟩, ⟨.polynomial 30, [57, 83, 75, 69, 76, 22, 32], ⟨378, true, (79109/500000)⟩⟩, ⟨.polynomial 31, [58, 6, 59, 70, 60, 23, 33], ⟨678, true, (13711/125000)⟩⟩]
def state3 : List Endpoint := [⟨678, true, (13711/125000)⟩, ⟨378, true, (79109/500000)⟩, ⟨369, true, (131659/1000000)⟩, ⟨456, true, (179729/1000000)⟩, ⟨568, true, (36777/250000)⟩, ⟨468, true, (12023/100000)⟩, ⟨56, true, (138693/1000000)⟩, ⟨146, true, (45829/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [116, 65, 93, 104, 27, 74, 53], ⟨257, true, (14943/125000)⟩⟩, ⟨.polynomial 33, [107, 66, 26, 105, 100, 75, 54], ⟨578, true, (119859/1000000)⟩⟩, ⟨.polynomial 34, [99, 66, 79, 10, 89, 82, 47], ⟨168, true, (140037/1000000)⟩⟩, ⟨.polynomial 35, [109, 66, 28, 17, 102, 74, 56], ⟨178, true, (15037/125000)⟩⟩, ⟨.polynomial 36, [113, 14, 84], ⟨13, true, (283733/1000000)⟩⟩, ⟨.polynomial 37, [112, 105, 10], ⟨48, true, (30623/100000)⟩⟩, ⟨.polynomial 38, [110, 20, 73], ⟨15, true, (17653/62500)⟩⟩, ⟨.polynomial 39, [111, 24, 72], ⟨59, true, (12709/40000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (12709/40000)⟩, ⟨15, true, (17653/62500)⟩, ⟨48, true, (30623/100000)⟩, ⟨13, true, (283733/1000000)⟩, ⟨178, true, (15037/125000)⟩, ⟨168, true, (140037/1000000)⟩, ⟨578, true, (119859/1000000)⟩, ⟨257, true, (14943/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨59, true, (12709/40000)⟩, ⟨15, true, (17653/62500)⟩, ⟨48, true, (30623/100000)⟩, ⟨13, true, (283733/1000000)⟩, ⟨178, true, (15037/125000)⟩, ⟨168, true, (140037/1000000)⟩, ⟨578, true, (119859/1000000)⟩, ⟨257, true, (14943/125000)⟩, ⟨678, true, (13711/125000)⟩, ⟨378, true, (79109/500000)⟩, ⟨369, true, (131659/1000000)⟩, ⟨456, true, (179729/1000000)⟩, ⟨568, true, (36777/250000)⟩, ⟨126, true, (11561/100000)⟩, ⟨69, true, (10509/62500)⟩, ⟨16, true, (97733/1000000)⟩, ⟨346, true, (114429/1000000)⟩, ⟨269, true, (26869/200000)⟩, ⟨17, true, (1507/15625)⟩, ⟨279, true, (5269/40000)⟩, ⟨79, true, (5269/40000)⟩, ⟨129, true, (111489/1000000)⟩, ⟨268, true, (104741/1000000)⟩, ⟨38, true, (104741/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨148, true, (2268/15625)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (9419/62500)⟩, ⟨29, true, (103239/1000000)⟩, ⟨28, true, (97719/1000000)⟩, ⟨349, true, (354029/1000000)⟩, ⟨689, false, (37989243164583/62750000000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨149, false, (3219038233/6250000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨389, false, (86212428390629/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 29, 31, 32, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 71, 73, 74, 75, 77, 78, 79, 80, 81, 82, 84, 86, 88, 89, 90, 91, 94, 95, 96, 99, 101, 103, 105, 106, 107, 108, 109, 112, 115, 117, 119, 121, 122, 123, 124, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [15, 82, 5], ⟨18, true, (33077/100000)⟩⟩, ⟨.polynomial 41, [81, 18, 11], ⟨239, true, (89751/250000)⟩⟩, ⟨.polynomial 42, [80, 78, 13], ⟨245, true, (365729/1000000)⟩⟩, ⟨.polynomial 43, [79, 25, 15], ⟨258, true, (344849/1000000)⟩⟩, ⟨.polynomial 44, [11, 23, 62], ⟨259, true, (344269/1000000)⟩⟩, ⟨.polynomial 45, [80, 27, 13], ⟨278, true, (307429/1000000)⟩⟩, ⟨.polynomial 46, [15, 74, 62], ⟨389, true, (172109/500000)⟩⟩, ⟨.polynomial 47, [67, 13, 11], ⟨158, true, (66631/200000)⟩⟩]
def state5 : List Endpoint := [⟨158, true, (66631/200000)⟩, ⟨389, true, (172109/500000)⟩, ⟨278, true, (307429/1000000)⟩, ⟨259, true, (344269/1000000)⟩, ⟨258, true, (344849/1000000)⟩, ⟨245, true, (365729/1000000)⟩, ⟨239, true, (89751/250000)⟩, ⟨18, true, (33077/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [12, 65, 64], ⟨189, true, (38287/125000)⟩⟩, ⟨.polynomial 49, [10, 41], ⟨16, true, (25961/250000)⟩⟩, ⟨.polynomial 50, [69, 41], ⟨589, true, (113889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [66, 27, 96, 97, 12, 82, 78], ⟨156, true, (61581/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [67, 28, 97, 98, 96, 36, 78], ⟨567, true, (49747/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [66, 82, 3, 99, 15, 85, 38], ⟨468, true, (26079/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [67, 83, 4, 100, 34, 82, 71], ⟨679, true, (12307/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [68, 84, 5, 101, 96, 8, 6], ⟨689, true, (183447/500000)⟩⟩]
def state6 : List Endpoint := [⟨689, true, (183447/500000)⟩, ⟨679, true, (12307/125000)⟩, ⟨468, true, (26079/200000)⟩, ⟨567, true, (49747/500000)⟩, ⟨156, true, (61581/200000)⟩, ⟨589, true, (113889/1000000)⟩, ⟨16, true, (25961/250000)⟩, ⟨189, true, (38287/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [67, 2, 98, 101, 99, 78, 7], ⟨169, true, (35579/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [66, 77, 35, 101, 19, 82, 42], ⟨478, true, (26079/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [65, 76, 38, 102, 109, 15, 95], ⟨247, true, (88697/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [66, 77, 39, 103, 107, 95, 36], ⟨267, true, (3953/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [65, 4, 34, 102, 68, 20], ⟨56, false, (47861/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [66, 5, 35, 103, 113, 100, 19], ⟨236, true, (15153/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [67, 6, 36, 104, 51, 96], ⟨268, true, (114541/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [68, 7, 37, 105, 25, 49], ⟨468, true, (1743/12500)⟩⟩]
def state7 : List Endpoint := [⟨468, true, (1743/12500)⟩, ⟨268, true, (114541/1000000)⟩, ⟨236, true, (15153/125000)⟩, ⟨56, false, (47861/125000)⟩, ⟨267, true, (3953/40000)⟩, ⟨247, true, (88697/250000)⟩, ⟨478, true, (26079/200000)⟩, ⟨169, true, (35579/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [68, 51, 100, 2, 113, 27, 25], ⟨16, true, (9191/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [68, 94, 38, 3, 22, 98, 92], ⟨456, true, (93099/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [69, 95, 39, 4, 103, 56, 88], ⟨469, true, (17531/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [70, 96, 40, 5, 23, 97, 19], ⟨568, true, (172599/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [71, 97, 41, 6, 102, 21, 19], ⟨689, true, (36757/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [70, 3, 105, 107, 106, 24], ⟨269, true, (6997/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [69, 3, 0, 108, 109, 102, 23], ⟨368, true, (23931/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [70, 92, 50, 12, 110, 103, 24], ⟨378, true, (3042/15625)⟩⟩]
def state8 : List Endpoint := [⟨378, true, (3042/15625)⟩, ⟨368, true, (23931/200000)⟩, ⟨269, true, (6997/50000)⟩, ⟨689, true, (36757/100000)⟩, ⟨568, true, (172599/1000000)⟩, ⟨469, true, (17531/50000)⟩, ⟨456, true, (93099/500000)⟩, ⟨16, true, (9191/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨378, true, (3042/15625)⟩, ⟨368, true, (23931/200000)⟩, ⟨269, true, (6997/50000)⟩, ⟨689, true, (36757/100000)⟩, ⟨568, true, (172599/1000000)⟩, ⟨469, true, (17531/50000)⟩, ⟨16, true, (9191/62500)⟩, ⟨468, true, (1743/12500)⟩, ⟨268, true, (114541/1000000)⟩, ⟨236, true, (15153/125000)⟩, ⟨56, false, (47861/125000)⟩, ⟨267, true, (3953/40000)⟩, ⟨247, true, (88697/250000)⟩, ⟨478, true, (26079/200000)⟩, ⟨169, true, (35579/250000)⟩, ⟨679, true, (12307/125000)⟩, ⟨567, true, (49747/500000)⟩, ⟨156, true, (61581/200000)⟩, ⟨589, true, (113889/1000000)⟩, ⟨189, true, (38287/125000)⟩, ⟨158, true, (66631/200000)⟩, ⟨278, true, (307429/1000000)⟩, ⟨245, true, (365729/1000000)⟩, ⟨239, true, (89751/250000)⟩, ⟨18, true, (33077/100000)⟩, ⟨59, true, (12709/40000)⟩, ⟨13, true, (283733/1000000)⟩, ⟨168, true, (140037/1000000)⟩, ⟨257, true, (14943/125000)⟩, ⟨369, true, (131659/1000000)⟩, ⟨279, true, (5269/40000)⟩, ⟨129, true, (111489/1000000)⟩, ⟨38, true, (104741/1000000)⟩, ⟨357, true, (9419/62500)⟩, ⟨29, true, (103239/1000000)⟩, ⟨149, false, (3219038233/6250000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨389, false, (86212428390629/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 24, 26, 29, 30, 31, 32, 35, 37, 39, 42, 51, 53, 55, 56, 60, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 100, 101, 103, 104, 106, 108, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [40, 4, 8, 72, 34, 25, 75], ⟨69, true, (199457/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [40, 4, 3, 9, 23, 67, 66], ⟨456, true, (51843/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [41, 60, 32, 23, 24, 68, 67], ⟨457, true, (121937/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [41, 63, 70, 36, 71, 20, 17], ⟨167, true, (32353/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [41, 62, 71, 4, 30, 28, 81], ⟨17, true, (151011/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [42, 63, 72, 5, 37, 52], ⟨78, false, (312497/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,8, true⟩, [43, 64, 73, 6, 80, 45], ⟨278, false, (626583/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [44, 65, 74, 7, 30, 78], ⟨279, true, (35639/250000)⟩⟩]
def state9 : List Endpoint := [⟨279, true, (35639/250000)⟩, ⟨278, false, (626583/1000000)⟩, ⟨78, false, (312497/500000)⟩, ⟨17, true, (151011/1000000)⟩, ⟨167, true, (32353/250000)⟩, ⟨457, true, (121937/1000000)⟩, ⟨456, true, (51843/250000)⟩, ⟨69, true, (199457/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [44, 69, 72, 5, 93, 92, 91], ⟨27, true, (69131/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [44, 68, 71, 73, 88, 15, 8], ⟨67, true, (121983/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [45, 69, 72, 74, 17, 37, 13], ⟨678, true, (9037/50000)⟩⟩, ⟨.polynomial 51, [96, 54], ⟨25, true, (87459/500000)⟩⟩, ⟨.polynomial 52, [2, 27], ⟨89, true, (727289/1000000)⟩⟩, ⟨.polynomial 53, [24, 28], ⟨249, true, (704131/1000000)⟩⟩, ⟨.polynomial 54, [25, 29], ⟨289, true, (704131/1000000)⟩⟩, ⟨.polynomial 55, [95, 21, 83], ⟨13, true, (5204/15625)⟩⟩]
def state10 : List Endpoint := [⟨13, true, (5204/15625)⟩, ⟨289, true, (704131/1000000)⟩, ⟨249, true, (704131/1000000)⟩, ⟨89, true, (727289/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨678, true, (9037/50000)⟩, ⟨67, true, (121983/1000000)⟩, ⟨27, true, (69131/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [96, 15, 45], ⟨39, true, (106029/250000)⟩⟩, ⟨.polynomial 57, [96, 93, 24], ⟨48, true, (1017/3125)⟩⟩, ⟨.polynomial 58, [96, 13, 79], ⟨15, true, (337011/1000000)⟩⟩, ⟨.polynomial 59, [9, 95, 8], ⟨78, true, (395723/1000000)⟩⟩, ⟨.polynomial 60, [67, 96, 23], ⟨69, false, (16637/40000)⟩⟩, ⟨.polynomial 61, [30, 23, 50], ⟨239, true, (392823/1000000)⟩⟩, ⟨.polynomial 0, [95, 94, 20], ⟨245, true, (98343/250000)⟩⟩, ⟨.polynomial 62, [51, 15, 83], ⟨259, true, (3551/10000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (3551/10000)⟩, ⟨245, true, (98343/250000)⟩, ⟨239, true, (392823/1000000)⟩, ⟨69, false, (16637/40000)⟩, ⟨78, true, (395723/1000000)⟩, ⟨15, true, (337011/1000000)⟩, ⟨48, true, (1017/3125)⟩, ⟨39, true, (106029/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [24, 91, 82], ⟨389, true, (23793/62500)⟩⟩, ⟨.polynomial 64, [22, 89, 86], ⟨145, true, (307937/1000000)⟩⟩, ⟨.polynomial 65, [87, 42, 22], ⟨156, true, (160953/500000)⟩⟩, ⟨.polynomial 66, [43, 87, 42], ⟨569, true, (5819/20000)⟩⟩, ⟨.polynomial 67, [17, 43, 86], ⟨689, true, (93049/250000)⟩⟩, ⟨.polynomial 3, [115, 14, 63, 103, 73], ⟨28, true, (24929/250000)⟩⟩, ⟨.polynomial 4, [115, 61, 113, 16, 72], ⟨29, true, (110199/1000000)⟩⟩, ⟨.polynomial 68, [110, 2, 107, 36, 10], ⟨468, true, (8081/50000)⟩⟩]
def state12 : List Endpoint := [⟨468, true, (8081/50000)⟩, ⟨29, true, (110199/1000000)⟩, ⟨28, true, (24929/250000)⟩, ⟨689, true, (93049/250000)⟩, ⟨569, true, (5819/20000)⟩, ⟨156, true, (160953/500000)⟩, ⟨145, true, (307937/1000000)⟩, ⟨389, true, (23793/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨468, true, (8081/50000)⟩, ⟨29, true, (110199/1000000)⟩, ⟨28, true, (24929/250000)⟩, ⟨689, true, (93049/250000)⟩, ⟨569, true, (5819/20000)⟩, ⟨156, true, (160953/500000)⟩, ⟨145, true, (307937/1000000)⟩, ⟨389, true, (23793/62500)⟩, ⟨259, true, (3551/10000)⟩, ⟨245, true, (98343/250000)⟩, ⟨239, true, (392823/1000000)⟩, ⟨78, true, (395723/1000000)⟩, ⟨15, true, (337011/1000000)⟩, ⟨48, true, (1017/3125)⟩, ⟨39, true, (106029/250000)⟩, ⟨13, true, (5204/15625)⟩, ⟨289, true, (704131/1000000)⟩, ⟨249, true, (704131/1000000)⟩, ⟨89, true, (727289/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨678, true, (9037/50000)⟩, ⟨27, true, (69131/500000)⟩, ⟨278, false, (626583/1000000)⟩, ⟨78, false, (312497/500000)⟩, ⟨17, true, (151011/1000000)⟩, ⟨457, true, (121937/1000000)⟩, ⟨69, true, (199457/1000000)⟩, ⟨368, true, (23931/200000)⟩, ⟨469, true, (17531/50000)⟩, ⟨16, true, (9191/62500)⟩, ⟨236, true, (15153/125000)⟩, ⟨56, false, (47861/125000)⟩, ⟨267, true, (3953/40000)⟩, ⟨247, true, (88697/250000)⟩, ⟨478, true, (26079/200000)⟩, ⟨169, true, (35579/250000)⟩, ⟨679, true, (12307/125000)⟩, ⟨589, true, (113889/1000000)⟩, ⟨189, true, (38287/125000)⟩, ⟨158, true, (66631/200000)⟩, ⟨149, false, (3219038233/6250000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨389, false, (86212428390629/125500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 29, 31, 33, 37, 38, 41, 42, 43, 44, 45, 46, 47, 50, 51, 52, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 108, 109, 110, 111, 113, 114, 115, 117, 118] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 10, [2, 7, 18, 75, 43], ⟨38, true, (60239/500000)⟩⟩, ⟨.polynomial 11, [3, 4, 77, 17, 51], ⟨268, true, (23411/200000)⟩⟩, ⟨.polynomial 69, [15, 39, 20, 70, 55], ⟨489, true, (23891/200000)⟩⟩, ⟨.polynomial 13, [4, 68, 80, 20, 58], ⟨129, true, (114933/1000000)⟩⟩, ⟨.polynomial 14, [18, 65, 22, 73, 46], ⟨79, true, (77939/500000)⟩⟩, ⟨.polynomial 15, [15, 66, 21, 74, 47], ⟨279, true, (74253/500000)⟩⟩, ⟨.polynomial 70, [23, 67, 0, 3, 49], ⟨479, true, (1899/20000)⟩⟩, ⟨.polynomial 71, [82, 33, 14, 88, 17, 83, 50], ⟨36, true, (25809/250000)⟩⟩]
def state13 : List Endpoint := [⟨36, true, (25809/250000)⟩, ⟨479, true, (1899/20000)⟩, ⟨279, true, (74253/500000)⟩, ⟨79, true, (77939/500000)⟩, ⟨129, true, (114933/1000000)⟩, ⟨489, true, (23891/200000)⟩, ⟨268, true, (23411/200000)⟩, ⟨38, true, (60239/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [14, 84, 47, 87, 76, 37, 39], ⟨148, true, (191433/1000000)⟩⟩, ⟨.polynomial 18, [18, 27, 76, 11, 17, 22, 54], ⟨58, true, (117209/250000)⟩⟩, ⟨.polynomial 73, [42, 28, 46, 12, 4, 86, 33], ⟨269, true, (76403/500000)⟩⟩, ⟨.polynomial 74, [82, 87, 16, 10, 81, 1, 62], ⟨356, true, (35013/200000)⟩⟩, ⟨.polynomial 23, [83, 93, 24, 42, 27, 85, 71], ⟨126, true, (138353/1000000)⟩⟩, ⟨.polynomial 75, [89, 7, 16, 34, 31, 45, 35], ⟨69, true, (218879/1000000)⟩⟩, ⟨.polynomial 29, [52, 6, 32, 84, 91, 41, 65], ⟨369, true, (73299/500000)⟩⟩, ⟨.polynomial 76, [90, 43, 22, 89, 25, 15, 58], ⟨346, true, (150029/1000000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (150029/1000000)⟩, ⟨369, true, (73299/500000)⟩, ⟨69, true, (218879/1000000)⟩, ⟨126, true, (138353/1000000)⟩, ⟨356, true, (35013/200000)⟩, ⟨269, true, (76403/500000)⟩, ⟨58, true, (117209/250000)⟩, ⟨148, true, (191433/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [91, 9, 23, 49, 26, 50, 59], ⟨347, true, (222609/1000000)⟩⟩, ⟨.polynomial 32, [100, 80, 34, 95, 18, 42, 72], ⟨257, true, (125251/1000000)⟩⟩, ⟨.polynomial 33, [31, 81, 15, 96, 36, 43, 73], ⟨578, true, (155337/1000000)⟩⟩, ⟨.polynomial 34, [94, 54, 26, 6, 35, 89, 66], ⟨168, true, (17449/100000)⟩⟩, ⟨.polynomial 35, [33, 82, 17, 44, 38, 86, 75], ⟨178, true, (69239/500000)⟩⟩, ⟨.polynomial 78, [30, 24, 88, 19, 29, 21, 66], ⟨568, true, (12247/50000)⟩⟩, ⟨.polynomial 79, [14, 101, 6], ⟨34, true, (69253/200000)⟩⟩, ⟨.polynomial 36, [15, 52, 93], ⟨13, true, (85823/250000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (85823/250000)⟩, ⟨34, true, (69253/200000)⟩, ⟨568, true, (12247/50000)⟩, ⟨178, true, (69239/500000)⟩, ⟨168, true, (17449/100000)⟩, ⟨578, true, (155337/1000000)⟩, ⟨257, true, (125251/1000000)⟩, ⟨347, true, (222609/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [103, 100, 24], ⟨48, true, (17381/50000)⟩⟩, ⟨.polynomial 39, [103, 20, 88], ⟨59, true, (170939/500000)⟩⟩, ⟨.polynomial 40, [55, 102, 6], ⟨18, true, (207273/500000)⟩⟩, ⟨.polynomial 80, [103, 13, 77], ⟨689, false, (70577/125000)⟩⟩, ⟨.polynomial 41, [58, 17, 13], ⟨239, true, (105157/250000)⟩⟩, ⟨.polynomial 45, [61, 27, 49], ⟨278, true, (19831/50000)⟩⟩, ⟨.polynomial 81, [13, 99, 23], ⟨349, true, (410559/1000000)⟩⟩, ⟨.polynomial 82, [97, 24, 93], ⟨149, true, (5619/20000)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (5619/20000)⟩, ⟨349, true, (410559/1000000)⟩, ⟨278, true, (19831/50000)⟩, ⟨239, true, (105157/250000)⟩, ⟨689, false, (70577/125000)⟩, ⟨18, true, (207273/500000)⟩, ⟨59, true, (170939/500000)⟩, ⟨48, true, (17381/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [96, 13, 11], ⟨158, true, (77363/200000)⟩⟩, ⟨.polynomial 48, [12, 95, 94], ⟨189, true, (162239/500000)⟩⟩, ⟨.polynomial 50, [38, 6], ⟨589, true, (2037/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [95, 19, 114, 27, 47, 106, 41], ⟨156, true, (338387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [94, 106, 65, 28, 31, 105, 98], ⟨679, true, (5093/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [95, 107, 66, 29, 55, 44, 3], ⟨689, true, (393763/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [94, 38, 114, 117, 115, 6, 4], ⟨169, true, (72401/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [93, 103, 63, 117, 14, 107, 30], ⟨478, true, (142749/1000000)⟩⟩]
def state17 : List Endpoint := [⟨478, true, (142749/1000000)⟩, ⟨169, true, (72401/500000)⟩, ⟨689, true, (393763/1000000)⟩, ⟨679, true, (5093/50000)⟩, ⟨156, true, (338387/1000000)⟩, ⟨589, true, (2037/15625)⟩, ⟨189, true, (162239/500000)⟩, ⟨158, true, (77363/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨478, true, (142749/1000000)⟩, ⟨169, true, (72401/500000)⟩, ⟨689, true, (393763/1000000)⟩, ⟨679, true, (5093/50000)⟩, ⟨156, true, (338387/1000000)⟩, ⟨589, true, (2037/15625)⟩, ⟨189, true, (162239/500000)⟩, ⟨158, true, (77363/200000)⟩, ⟨149, true, (5619/20000)⟩, ⟨349, true, (410559/1000000)⟩, ⟨278, true, (19831/50000)⟩, ⟨239, true, (105157/250000)⟩, ⟨689, false, (70577/125000)⟩, ⟨18, true, (207273/500000)⟩, ⟨59, true, (170939/500000)⟩, ⟨48, true, (17381/50000)⟩, ⟨13, true, (85823/250000)⟩, ⟨34, true, (69253/200000)⟩, ⟨568, true, (12247/50000)⟩, ⟨168, true, (17449/100000)⟩, ⟨257, true, (125251/1000000)⟩, ⟨346, true, (150029/1000000)⟩, ⟨369, true, (73299/500000)⟩, ⟨69, true, (218879/1000000)⟩, ⟨126, true, (138353/1000000)⟩, ⟨356, true, (35013/200000)⟩, ⟨269, true, (76403/500000)⟩, ⟨36, true, (25809/250000)⟩, ⟨479, true, (1899/20000)⟩, ⟨279, true, (74253/500000)⟩, ⟨79, true, (77939/500000)⟩, ⟨129, true, (114933/1000000)⟩, ⟨489, true, (23891/200000)⟩, ⟨29, true, (110199/1000000)⟩, ⟨28, true, (24929/250000)⟩, ⟨389, true, (23793/62500)⟩, ⟨245, true, (98343/250000)⟩, ⟨78, true, (395723/1000000)⟩, ⟨15, true, (337011/1000000)⟩, ⟨289, true, (704131/1000000)⟩, ⟨249, true, (704131/1000000)⟩, ⟨89, true, (727289/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨27, true, (69131/500000)⟩, ⟨278, false, (626583/1000000)⟩, ⟨149, false, (3219038233/6250000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨389, false, (86212428390629/125500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 41, 42, 47, 49, 51, 52, 56, 57, 58, 59, 61, 62, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [57, 66, 30, 80, 85, 36, 40], ⟨247, true, (182959/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [58, 67, 31, 81, 84, 76, 27], ⟨267, true, (101427/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [57, 4, 25, 80, 60, 16], ⟨56, false, (353457/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [58, 5, 26, 81, 58], ⟨69, false, (97433/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 6, 27, 82, 90, 81, 15], ⟨236, true, (63881/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [60, 7, 28, 83, 39, 44], ⟨268, true, (29877/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [61, 8, 29, 84, 21, 38], ⟨468, true, (84421/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [61, 32, 82, 2, 91, 23, 45], ⟨16, true, (33063/200000)⟩⟩]
def state18 : List Endpoint := [⟨16, true, (33063/200000)⟩, ⟨468, true, (84421/500000)⟩, ⟨268, true, (29877/250000)⟩, ⟨236, true, (63881/500000)⟩, ⟨69, false, (97433/250000)⟩, ⟨56, false, (353457/1000000)⟩, ⟨267, true, (101427/1000000)⟩, ⟨247, true, (182959/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [61, 80, 32, 3, 48, 17, 16], ⟨469, true, (1471/4000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [59, 0, 35, 85, 86, 83, 44], ⟨368, true, (4941/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [60, 38, 39, 9, 87, 84, 45], ⟨378, true, (213103/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [60, 29, 5, 86, 54, 91, 48], ⟨67, true, (70243/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [60, 14, 38, 6, 48, 82, 81], ⟨456, true, (227941/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [61, 77, 42, 23, 49, 83, 82], ⟨457, true, (12487/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [61, 78, 85, 3, 30, 27, 93], ⟨17, true, (34083/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [62, 79, 86, 4, 26, 54], ⟨279, true, (15227/100000)⟩⟩]
def state19 : List Endpoint := [⟨279, true, (15227/100000)⟩, ⟨17, true, (34083/200000)⟩, ⟨457, true, (12487/100000)⟩, ⟨456, true, (227941/1000000)⟩, ⟨67, true, (70243/500000)⟩, ⟨378, true, (213103/1000000)⟩, ⟨368, true, (4941/40000)⟩, ⟨469, true, (1471/4000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [62, 83, 84, 2, 101, 58, 100], ⟨27, true, (69237/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [63, 84, 85, 3, 34, 99, 33], ⟨37, true, (376829/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [64, 85, 86, 4, 39, 43, 90], ⟨367, true, (1822/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [64, 84, 47, 87, 12, 38, 21], ⟨678, true, (3289/15625)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [32, 84, 23, 0, 101, 35, 80], ⟨47, false, (470277/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [33, 85, 24, 1, 44, 62], ⟨79, true, (167259/1000000)⟩⟩, ⟨.polynomial 52, [10, 25], ⟨89, true, (187299/250000)⟩⟩, ⟨.polynomial 53, [21, 26], ⟨249, true, (710137/1000000)⟩⟩]
def state20 : List Endpoint := [⟨249, true, (710137/1000000)⟩, ⟨89, true, (187299/250000)⟩, ⟨79, true, (167259/1000000)⟩, ⟨47, false, (470277/1000000)⟩, ⟨678, true, (3289/15625)⟩, ⟨367, true, (1822/15625)⟩, ⟨37, true, (376829/1000000)⟩, ⟨27, true, (69237/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 54, [22, 27], ⟨289, true, (710137/1000000)⟩⟩, ⟨.polynomial 55, [52, 17, 97], ⟨13, true, (361551/1000000)⟩⟩, ⟨.polynomial 57, [107, 104, 19], ⟨48, true, (177421/500000)⟩⟩, ⟨.polynomial 58, [107, 12, 94], ⟨15, true, (71283/200000)⟩⟩, ⟨.polynomial 59, [16, 106, 8], ⟨78, true, (221991/500000)⟩⟩, ⟨.polynomial 83, [84, 7, 93], ⟨78, false, (154059/250000)⟩⟩, ⟨.polynomial 83, [85, 1, 94], ⟨79, false, (339513/1000000)⟩⟩, ⟨.polynomial 84, [26, 29, 12], ⟨237, true, (345797/1000000)⟩⟩]
def state21 : List Endpoint := [⟨237, true, (345797/1000000)⟩, ⟨79, false, (339513/1000000)⟩, ⟨78, false, (154059/250000)⟩, ⟨78, true, (221991/500000)⟩, ⟨15, true, (71283/200000)⟩, ⟨48, true, (177421/500000)⟩, ⟨13, true, (361551/1000000)⟩, ⟨289, true, (710137/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨237, true, (345797/1000000)⟩, ⟨79, false, (339513/1000000)⟩, ⟨78, false, (154059/250000)⟩, ⟨78, true, (221991/500000)⟩, ⟨15, true, (71283/200000)⟩, ⟨48, true, (177421/500000)⟩, ⟨13, true, (361551/1000000)⟩, ⟨289, true, (710137/1000000)⟩, ⟨249, true, (710137/1000000)⟩, ⟨89, true, (187299/250000)⟩, ⟨47, false, (470277/1000000)⟩, ⟨678, true, (3289/15625)⟩, ⟨37, true, (376829/1000000)⟩, ⟨27, true, (69237/500000)⟩, ⟨279, true, (15227/100000)⟩, ⟨17, true, (34083/200000)⟩, ⟨457, true, (12487/100000)⟩, ⟨456, true, (227941/1000000)⟩, ⟨67, true, (70243/500000)⟩, ⟨378, true, (213103/1000000)⟩, ⟨368, true, (4941/40000)⟩, ⟨469, true, (1471/4000)⟩, ⟨16, true, (33063/200000)⟩, ⟨236, true, (63881/500000)⟩, ⟨69, false, (97433/250000)⟩, ⟨56, false, (353457/1000000)⟩, ⟨267, true, (101427/1000000)⟩, ⟨247, true, (182959/500000)⟩, ⟨478, true, (142749/1000000)⟩, ⟨169, true, (72401/500000)⟩, ⟨679, true, (5093/50000)⟩, ⟨156, true, (338387/1000000)⟩, ⟨589, true, (2037/15625)⟩, ⟨189, true, (162239/500000)⟩, ⟨158, true, (77363/200000)⟩, ⟨689, false, (70577/125000)⟩, ⟨257, true, (125251/1000000)⟩, ⟨369, true, (73299/500000)⟩, ⟨69, true, (218879/1000000)⟩, ⟨269, true, (76403/500000)⟩, ⟨129, true, (114933/1000000)⟩, ⟨29, true, (110199/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨278, false, (626583/1000000)⟩, ⟨149, false, (3219038233/6250000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨389, false, (86212428390629/125500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133429533/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 44, 52, 54, 55, 58, 63, 65, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 61, [23, 39, 37], ⟨239, true, (213583/500000)⟩⟩, ⟨.polynomial 0, [75, 74, 18], ⟨245, true, (413941/1000000)⟩⟩, ⟨.polynomial 62, [38, 16, 66], ⟨259, true, (370521/1000000)⟩⟩, ⟨.polynomial 63, [22, 72, 65], ⟨389, true, (399103/1000000)⟩⟩, ⟨.polynomial 64, [20, 70, 69], ⟨145, true, (31087/100000)⟩⟩, ⟨.polynomial 67, [16, 35, 67], ⟨689, true, (101339/250000)⟩⟩, ⟨.polynomial 3, [90, 13, 47, 81, 57], ⟨28, true, (50659/500000)⟩⟩, ⟨.polynomial 4, [90, 47, 89, 15, 57], ⟨29, true, (111933/1000000)⟩⟩]
def state22 : List Endpoint := [⟨29, true, (111933/1000000)⟩, ⟨28, true, (50659/500000)⟩, ⟨689, true, (101339/250000)⟩, ⟨145, true, (31087/100000)⟩, ⟨389, true, (399103/1000000)⟩, ⟨259, true, (370521/1000000)⟩, ⟨245, true, (413941/1000000)⟩, ⟨239, true, (213583/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 85, [89, 2, 84, 47, 32], ⟨268, true, (133191/1000000)⟩⟩, ⟨.polynomial 68, [88, 3, 85, 30, 33], ⟨468, true, (92241/500000)⟩⟩, ⟨.polynomial 86, [22, 72, 13, 79, 11], ⟨378, true, (224837/1000000)⟩⟩, ⟨.polynomial 10, [4, 7, 20, 86, 58], ⟨38, true, (125627/1000000)⟩⟩, ⟨.polynomial 69, [17, 44, 21, 80, 68], ⟨489, true, (132271/1000000)⟩⟩, ⟨.polynomial 87, [5, 46, 90, 20, 66], ⟨129, true, (58393/500000)⟩⟩, ⟨.polynomial 88, [52, 76, 23, 44, 49], ⟨79, true, (171211/1000000)⟩⟩, ⟨.polynomial 15, [14, 77, 22, 84, 61], ⟨279, true, (9623/62500)⟩⟩]
def state23 : List Endpoint := [⟨279, true, (9623/62500)⟩, ⟨79, true, (171211/1000000)⟩, ⟨129, true, (58393/500000)⟩, ⟨489, true, (132271/1000000)⟩, ⟨38, true, (125627/1000000)⟩, ⟨378, true, (224837/1000000)⟩, ⟨468, true, (92241/500000)⟩, ⟨268, true, (133191/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 70, [24, 78, 0, 3, 63], ⟨479, true, (98583/1000000)⟩⟩, ⟨.polynomial 71, [92, 55, 13, 98, 16, 93, 64], ⟨36, true, (55447/500000)⟩⟩, ⟨.polynomial 72, [13, 94, 52, 97, 86, 40, 43], ⟨148, true, (56767/250000)⟩⟩, ⟨.polynomial 89, [87, 4, 6, 97, 86, 22, 29], ⟨589, true, (29563/200000)⟩⟩, ⟨.polynomial 18, [18, 29, 87, 13, 17, 25, 69], ⟨58, true, (20583/40000)⟩⟩, ⟨.polynomial 73, [47, 30, 51, 14, 5, 97, 23], ⟨269, true, (81647/500000)⟩⟩, ⟨.polynomial 74, [93, 98, 53, 10, 92, 1, 76], ⟨356, true, (37133/200000)⟩⟩, ⟨.polynomial 23, [94, 104, 27, 46, 29, 96, 84], ⟨126, true, (146719/1000000)⟩⟩]
def state24 : List Endpoint := [⟨126, true, (146719/1000000)⟩, ⟨356, true, (37133/200000)⟩, ⟨269, true, (81647/500000)⟩, ⟨58, true, (20583/40000)⟩, ⟨589, true, (29563/200000)⟩, ⟨148, true, (56767/250000)⟩, ⟨36, true, (55447/500000)⟩, ⟨479, true, (98583/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 75, [100, 8, 18, 37, 33, 50, 67], ⟨69, true, (23371/100000)⟩⟩, ⟨.polynomial 29, [58, 7, 34, 95, 102, 45, 79], ⟨369, true, (77787/500000)⟩⟩, ⟨.polynomial 76, [101, 47, 22, 100, 25, 16, 73], ⟨346, true, (6851/40000)⟩⟩, ⟨.polynomial 77, [102, 10, 23, 54, 26, 55, 74], ⟨347, true, (246647/1000000)⟩⟩, ⟨.polynomial 32, [111, 92, 36, 106, 20, 44, 86], ⟨257, true, (126563/1000000)⟩⟩, ⟨.polynomial 33, [34, 93, 16, 107, 38, 45, 87], ⟨578, true, (82921/500000)⟩⟩, ⟨.polynomial 90, [18, 59, 26, 52, 39, 100, 89], ⟨168, true, (185213/1000000)⟩⟩, ⟨.polynomial 35, [36, 94, 18, 46, 40, 97, 89], ⟨178, true, (74777/500000)⟩⟩]
def state25 : List Endpoint := [⟨178, true, (74777/500000)⟩, ⟨168, true, (185213/1000000)⟩, ⟨578, true, (82921/500000)⟩, ⟨257, true, (126563/1000000)⟩, ⟨347, true, (246647/1000000)⟩, ⟨346, true, (6851/40000)⟩, ⟨369, true, (77787/500000)⟩, ⟨69, true, (23371/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨178, true, (74777/500000)⟩, ⟨168, true, (185213/1000000)⟩, ⟨578, true, (82921/500000)⟩, ⟨257, true, (126563/1000000)⟩, ⟨347, true, (246647/1000000)⟩, ⟨346, true, (6851/40000)⟩, ⟨369, true, (77787/500000)⟩, ⟨69, true, (23371/100000)⟩, ⟨126, true, (146719/1000000)⟩, ⟨356, true, (37133/200000)⟩, ⟨269, true, (81647/500000)⟩, ⟨589, true, (29563/200000)⟩, ⟨148, true, (56767/250000)⟩, ⟨36, true, (55447/500000)⟩, ⟨479, true, (98583/1000000)⟩, ⟨279, true, (9623/62500)⟩, ⟨79, true, (171211/1000000)⟩, ⟨129, true, (58393/500000)⟩, ⟨489, true, (132271/1000000)⟩, ⟨378, true, (224837/1000000)⟩, ⟨468, true, (92241/500000)⟩, ⟨268, true, (133191/1000000)⟩, ⟨29, true, (111933/1000000)⟩, ⟨689, true, (101339/250000)⟩, ⟨259, true, (370521/1000000)⟩, ⟨245, true, (413941/1000000)⟩, ⟨237, true, (345797/1000000)⟩, ⟨78, true, (221991/500000)⟩, ⟨15, true, (71283/200000)⟩, ⟨289, true, (710137/1000000)⟩, ⟨249, true, (710137/1000000)⟩, ⟨89, true, (187299/250000)⟩, ⟨678, true, (3289/15625)⟩, ⟨27, true, (69237/500000)⟩, ⟨17, true, (34083/200000)⟩, ⟨67, true, (70243/500000)⟩, ⟨16, true, (33063/200000)⟩, ⟨236, true, (63881/500000)⟩, ⟨267, true, (101427/1000000)⟩, ⟨25, true, (87459/500000)⟩, ⟨149, false, (3219038233/6250000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨389, false, (86212428390629/125500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 29, 30, 32, 35, 36, 39, 40, 41, 43, 45, 47, 50, 54, 55, 58, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 78, [25, 23, 62, 21, 24, 20, 45], ⟨568, true, (56711/200000)⟩⟩, ⟨.polynomial 91, [40, 24, 68, 32, 76, 12, 44], ⟨56, true, (22009/125000)⟩⟩, ⟨.polynomial 79, [15, 75, 7], ⟨34, true, (375169/1000000)⟩⟩, ⟨.polynomial 36, [16, 39, 68], ⟨13, true, (369209/1000000)⟩⟩, ⟨.polynomial 37, [77, 74, 24], ⟨48, true, (185241/500000)⟩⟩, ⟨.polynomial 92, [3, 75, 4], ⟨58, true, (552627/1000000)⟩⟩, ⟨.polynomial 39, [78, 22, 65], ⟨59, true, (357211/1000000)⟩⟩, ⟨.polynomial 40, [43, 77, 8], ⟨18, true, (55441/125000)⟩⟩]
def state26 : List Endpoint := [⟨18, true, (55441/125000)⟩, ⟨59, true, (357211/1000000)⟩, ⟨58, true, (552627/1000000)⟩, ⟨48, true, (185241/500000)⟩, ⟨13, true, (369209/1000000)⟩, ⟨34, true, (375169/1000000)⟩, ⟨56, true, (22009/125000)⟩, ⟨568, true, (56711/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 80, [78, 15, 57], ⟨689, false, (109957/200000)⟩⟩, ⟨.polynomial 93, [25, 58, 66], ⟨78, false, (153071/250000)⟩⟩, ⟨.polynomial 94, [47, 18, 75], ⟨123, true, (367481/1000000)⟩⟩, ⟨.polynomial 95, [19, 32, 12], ⟨128, true, (465123/1000000)⟩⟩, ⟨.polynomial 45, [50, 33, 44], ⟨278, true, (222557/500000)⟩⟩, ⟨.polynomial 81, [17, 77, 27], ⟨349, true, (43823/100000)⟩⟩, ⟨.polynomial 46, [33, 78, 71], ⟨389, true, (410837/1000000)⟩⟩, ⟨.polynomial 82, [76, 29, 73], ⟨149, true, (284583/1000000)⟩⟩]
def state27 : List Endpoint := [⟨149, true, (284583/1000000)⟩, ⟨389, true, (410837/1000000)⟩, ⟨349, true, (43823/100000)⟩, ⟨278, true, (222557/500000)⟩, ⟨128, true, (465123/1000000)⟩, ⟨123, true, (367481/1000000)⟩, ⟨78, false, (153071/250000)⟩, ⟨689, false, (109957/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [76, 18, 16], ⟨158, true, (102099/250000)⟩⟩, ⟨.polynomial 48, [17, 75, 74], ⟨189, true, (167777/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [74, 83, 54, 31, 34, 82, 76], ⟨679, true, (5201/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [75, 84, 55, 32, 50, 4, 1], ⟨689, true, (412697/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [73, 80, 54, 92, 15, 83, 32], ⟨478, true, (9437/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [72, 80, 37, 93, 98, 46, 51], ⟨247, true, (374757/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [73, 81, 38, 94, 97, 89, 32], ⟨267, true, (20581/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 55, 93, 58, 101, 49, 92], ⟨236, true, (131397/1000000)⟩⟩]
def state28 : List Endpoint := [⟨236, true, (131397/1000000)⟩, ⟨267, true, (20581/200000)⟩, ⟨247, true, (374757/1000000)⟩, ⟨478, true, (9437/62500)⟩, ⟨689, true, (412697/1000000)⟩, ⟨679, true, (5201/50000)⟩, ⟨189, true, (167777/500000)⟩, ⟨158, true, (102099/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [14, 56, 94, 59, 95, 82, 6], ⟨169, true, (37163/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [74, 5, 32, 95, 77, 18], ⟨56, false, (10403/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [75, 6, 33, 96, 75], ⟨68, false, (28761/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [76, 7, 34, 97, 76], ⟨69, false, (185399/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [77, 8, 35, 98, 23, 46], ⟨468, true, (7539/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [77, 94, 37, 5, 59, 15, 13], ⟨469, true, (23669/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [75, 0, 40, 98, 99, 96, 15], ⟨368, true, (126723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 45, 46, 9, 100, 97, 16], ⟨378, true, (45779/200000)⟩⟩]
def state29 : List Endpoint := [⟨378, true, (45779/200000)⟩, ⟨368, true, (126723/1000000)⟩, ⟨469, true, (23669/62500)⟩, ⟨468, true, (7539/40000)⟩, ⟨69, false, (185399/500000)⟩, ⟨68, false, (28761/125000)⟩, ⟨56, false, (10403/31250)⟩, ⟨169, true, (37163/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [76, 31, 53, 99, 108, 60, 24], ⟨16, true, (43727/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [77, 32, 54, 100, 66, 105, 60], ⟨67, true, (29621/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [77, 14, 44, 55, 77], ⟨268, false, (37563/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [78, 15, 45, 56, 60, 98, 97], ⟨456, true, (122057/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [79, 93, 51, 23, 61, 99, 98], ⟨457, true, (127053/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [79, 94, 101, 5, 33, 29, 108], ⟨17, true, (22231/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [80, 95, 102, 6, 27, 26, 55], ⟨127, true, (197883/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [80, 99, 100, 2, 36, 113, 35], ⟨37, true, (199427/500000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (199427/500000)⟩, ⟨127, true, (197883/1000000)⟩, ⟨17, true, (22231/125000)⟩, ⟨457, true, (127053/1000000)⟩, ⟨456, true, (122057/500000)⟩, ⟨268, false, (37563/125000)⟩, ⟨67, true, (29621/200000)⟩, ⟨16, true, (43727/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨37, true, (199427/500000)⟩, ⟨127, true, (197883/1000000)⟩, ⟨17, true, (22231/125000)⟩, ⟨457, true, (127053/1000000)⟩, ⟨456, true, (122057/500000)⟩, ⟨268, false, (37563/125000)⟩, ⟨67, true, (29621/200000)⟩, ⟨16, true, (43727/250000)⟩, ⟨378, true, (45779/200000)⟩, ⟨368, true, (126723/1000000)⟩, ⟨469, true, (23669/62500)⟩, ⟨468, true, (7539/40000)⟩, ⟨69, false, (185399/500000)⟩, ⟨68, false, (28761/125000)⟩, ⟨56, false, (10403/31250)⟩, ⟨169, true, (37163/250000)⟩, ⟨236, true, (131397/1000000)⟩, ⟨267, true, (20581/200000)⟩, ⟨247, true, (374757/1000000)⟩, ⟨478, true, (9437/62500)⟩, ⟨689, true, (412697/1000000)⟩, ⟨679, true, (5201/50000)⟩, ⟨189, true, (167777/500000)⟩, ⟨158, true, (102099/250000)⟩, ⟨689, false, (109957/200000)⟩, ⟨58, true, (552627/1000000)⟩, ⟨48, true, (185241/500000)⟩, ⟨168, true, (185213/1000000)⟩, ⟨257, true, (126563/1000000)⟩, ⟨346, true, (6851/40000)⟩, ⟨369, true, (77787/500000)⟩, ⟨69, true, (23371/100000)⟩, ⟨356, true, (37133/200000)⟩, ⟨269, true, (81647/500000)⟩, ⟨589, true, (29563/200000)⟩, ⟨479, true, (98583/1000000)⟩, ⟨129, true, (58393/500000)⟩, ⟨268, true, (133191/1000000)⟩, ⟨29, true, (111933/1000000)⟩, ⟨289, true, (710137/1000000)⟩, ⟨27, true, (69237/500000)⟩, ⟨149, false, (3219038233/6250000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨389, false, (86212428390629/125500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 31, 34, 35, 41, 43, 45, 46, 47, 49, 50, 51, 54, 57, 61, 62, 69, 73, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [42, 60, 61, 3, 29, 32, 65], ⟨367, true, (61007/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [42, 59, 36, 62, 12, 28, 21], ⟨678, true, (226877/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [26, 59, 23, 0, 75, 28, 56], ⟨47, false, (112849/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [27, 60, 24, 1, 16, 53], ⟨78, false, (601317/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [28, 61, 25, 2, 9, 48], ⟨278, false, (153307/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [29, 62, 26, 3, 38, 44], ⟨279, true, (161981/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 6,8, true⟩, [30, 63, 27, 4, 30], ⟨678, false, (70553/200000)⟩⟩, ⟨.polynomial 52, [13, 28], ⟨89, true, (30359/40000)⟩⟩]
def state31 : List Endpoint := [⟨89, true, (30359/40000)⟩, ⟨678, false, (70553/200000)⟩, ⟨279, true, (161981/1000000)⟩, ⟨278, false, (153307/250000)⟩, ⟨78, false, (601317/1000000)⟩, ⟨47, false, (112849/250000)⟩, ⟨678, true, (226877/1000000)⟩, ⟨367, true, (61007/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 53, [25, 29], ⟨249, true, (28551/40000)⟩⟩, ⟨.polynomial 57, [82, 79, 20], ⟨48, true, (14979/40000)⟩⟩, ⟨.polynomial 58, [82, 12, 70], ⟨15, true, (45481/125000)⟩⟩, ⟨.polynomial 96, [18, 81, 38], ⟨18, true, (453121/1000000)⟩⟩, ⟨.polynomial 59, [18, 82, 10], ⟨78, true, (233991/500000)⟩⟩, ⟨.polynomial 83, [63, 0, 70], ⟨79, false, (315513/1000000)⟩⟩, ⟨.polynomial 84, [30, 31, 13], ⟨237, true, (89079/250000)⟩⟩, ⟨.polynomial 61, [31, 48, 45], ⟨239, true, (90053/200000)⟩⟩]
def state32 : List Endpoint := [⟨239, true, (90053/200000)⟩, ⟨237, true, (89079/250000)⟩, ⟨79, false, (315513/1000000)⟩, ⟨78, true, (233991/500000)⟩, ⟨18, true, (453121/1000000)⟩, ⟨15, true, (45481/125000)⟩, ⟨48, true, (14979/40000)⟩, ⟨249, true, (28551/40000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 0, [84, 83, 20], ⟨245, true, (215057/500000)⟩⟩, ⟨.polynomial 97, [45, 18, 77], ⟨125, true, (208723/500000)⟩⟩, ⟨.polynomial 62, [46, 12, 77], ⟨259, true, (47693/125000)⟩⟩, ⟨.polynomial 98, [36, 56, 17], ⟨278, true, (462973/1000000)⟩⟩, ⟨.polynomial 99, [0, 14, 77], ⟨289, true, (358977/500000)⟩⟩, ⟨.polynomial 63, [29, 85, 78], ⟨389, true, (82979/200000)⟩⟩, ⟨.polynomial 64, [25, 83, 82], ⟨145, true, (313053/1000000)⟩⟩, ⟨.polynomial 67, [21, 44, 80], ⟨689, true, (423897/1000000)⟩⟩]
def state33 : List Endpoint := [⟨689, true, (423897/1000000)⟩, ⟨145, true, (313053/1000000)⟩, ⟨389, true, (82979/200000)⟩, ⟨289, true, (358977/500000)⟩, ⟨278, true, (462973/1000000)⟩, ⟨259, true, (47693/125000)⟩, ⟨125, true, (208723/500000)⟩, ⟨245, true, (215057/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 3, [102, 3, 62, 93, 72], ⟨28, true, (102497/1000000)⟩⟩, ⟨.polynomial 100, [102, 7, 101, 8, 72], ⟨25, true, (35703/200000)⟩⟩, ⟨.polynomial 4, [103, 62, 102, 17, 73], ⟨29, true, (112909/1000000)⟩⟩, ⟨.polynomial 85, [102, 3, 97, 60, 39], ⟨268, true, (147273/1000000)⟩⟩, ⟨.polynomial 68, [101, 4, 98, 38, 40], ⟨468, true, (2013/10000)⟩⟩, ⟨.polynomial 101, [46, 5, 1, 50, 22], ⟨269, true, (167081/1000000)⟩⟩, ⟨.polynomial 86, [30, 87, 17, 94, 16], ⟨378, true, (127753/500000)⟩⟩, ⟨.polynomial 102, [48, 88, 11, 52, 24], ⟨279, true, (81823/500000)⟩⟩]
def state34 : List Endpoint := [⟨279, true, (81823/500000)⟩, ⟨378, true, (127753/500000)⟩, ⟨269, true, (167081/1000000)⟩, ⟨468, true, (2013/10000)⟩, ⟨268, true, (147273/1000000)⟩, ⟨29, true, (112909/1000000)⟩, ⟨25, true, (35703/200000)⟩, ⟨28, true, (102497/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 10, [7, 10, 24, 101, 76], ⟨38, true, (16131/125000)⟩⟩, ⟨.polynomial 69, [23, 67, 25, 96, 86], ⟨489, true, (143683/1000000)⟩⟩, ⟨.polynomial 88, [65, 91, 26, 55, 58], ⟨79, true, (45783/250000)⟩⟩, ⟨.polynomial 70, [26, 92, 3, 1, 79], ⟨479, true, (102561/1000000)⟩⟩, ⟨.polynomial 103, [6, 93, 15, 57, 60], ⟨279, true, (1641/10000)⟩⟩, ⟨.polynomial 71, [106, 68, 15, 112, 21, 107, 81], ⟨36, true, (23319/200000)⟩⟩, ⟨.polynomial 72, [15, 108, 61, 111, 101, 45, 52], ⟨148, true, (62603/250000)⟩⟩, ⟨.polynomial 104, [16, 26, 0, 111, 102, 41, 36], ⟨158, true, (412789/1000000)⟩⟩]
def state35 : List Endpoint := [⟨158, true, (412789/1000000)⟩, ⟨148, true, (62603/250000)⟩, ⟨36, true, (23319/200000)⟩, ⟨279, true, (1641/10000)⟩, ⟨479, true, (102561/1000000)⟩, ⟨79, true, (45783/250000)⟩, ⟨489, true, (143683/1000000)⟩, ⟨38, true, (16131/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨158, true, (412789/1000000)⟩, ⟨36, true, (23319/200000)⟩, ⟨279, true, (1641/10000)⟩, ⟨479, true, (102561/1000000)⟩, ⟨79, true, (45783/250000)⟩, ⟨489, true, (143683/1000000)⟩, ⟨38, true, (16131/125000)⟩, ⟨378, true, (127753/500000)⟩, ⟨468, true, (2013/10000)⟩, ⟨268, true, (147273/1000000)⟩, ⟨29, true, (112909/1000000)⟩, ⟨25, true, (35703/200000)⟩, ⟨28, true, (102497/1000000)⟩, ⟨689, true, (423897/1000000)⟩, ⟨389, true, (82979/200000)⟩, ⟨259, true, (47693/125000)⟩, ⟨245, true, (215057/500000)⟩, ⟨239, true, (90053/200000)⟩, ⟨237, true, (89079/250000)⟩, ⟨78, true, (233991/500000)⟩, ⟨18, true, (453121/1000000)⟩, ⟨15, true, (45481/125000)⟩, ⟨48, true, (14979/40000)⟩, ⟨249, true, (28551/40000)⟩, ⟨89, true, (30359/40000)⟩, ⟨278, false, (153307/250000)⟩, ⟨78, false, (601317/1000000)⟩, ⟨47, false, (112849/250000)⟩, ⟨678, true, (226877/1000000)⟩, ⟨17, true, (22231/125000)⟩, ⟨457, true, (127053/1000000)⟩, ⟨67, true, (29621/200000)⟩, ⟨16, true, (43727/250000)⟩, ⟨368, true, (126723/1000000)⟩, ⟨469, true, (23669/62500)⟩, ⟨169, true, (37163/250000)⟩, ⟨267, true, (20581/200000)⟩, ⟨247, true, (374757/1000000)⟩, ⟨478, true, (9437/62500)⟩, ⟨679, true, (5201/50000)⟩, ⟨189, true, (167777/500000)⟩, ⟨58, true, (552627/1000000)⟩, ⟨27, true, (69237/500000)⟩, ⟨149, false, (3219038233/6250000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨389, false, (86212428390629/125500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨39, false, (13082670271/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 18, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 42, 43, 46, 47, 49, 50, 55, 57, 58, 59, 61, 62, 65, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 89, [64, 4, 5, 73, 63, 19, 27], ⟨589, true, (131/800)⟩⟩, ⟨.polynomial 73, [37, 25, 40, 13, 3, 72, 27], ⟨269, true, (34599/200000)⟩⟩, ⟨.polynomial 105, [23, 11, 2, 78, 22, 70, 56], ⟨126, true, (38253/250000)⟩⟩, ⟨.polynomial 75, [74, 5, 16, 45, 27, 39, 28], ⟨69, true, (24797/100000)⟩⟩, ⟨.polynomial 106, [25, 37, 4, 5, 45, 70, 56], ⟨356, true, (48351/250000)⟩⟩, ⟨.polynomial 29, [45, 6, 29, 71, 77, 38, 57], ⟨369, true, (40337/250000)⟩⟩, ⟨.polynomial 76, [76, 40, 20, 75, 23, 14, 52], ⟨346, true, (93807/500000)⟩⟩, ⟨.polynomial 77, [77, 10, 21, 44, 24, 45, 53], ⟨347, true, (132921/500000)⟩⟩]
def state36 : List Endpoint := [⟨347, true, (132921/500000)⟩, ⟨346, true, (93807/500000)⟩, ⟨369, true, (40337/250000)⟩, ⟨356, true, (48351/250000)⟩, ⟨69, true, (24797/100000)⟩, ⟨126, true, (38253/250000)⟩, ⟨269, true, (34599/200000)⟩, ⟨589, true, (131/800)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 32, [86, 68, 31, 81, 18, 38, 63], ⟨257, true, (127407/1000000)⟩⟩, ⟨.polynomial 33, [31, 69, 14, 82, 33, 39, 64], ⟨578, true, (172727/1000000)⟩⟩, ⟨.polynomial 90, [16, 45, 24, 42, 34, 76, 66], ⟨168, true, (195437/1000000)⟩⟩, ⟨.polynomial 35, [33, 70, 16, 40, 35, 73, 66], ⟨178, true, (156419/1000000)⟩⟩, ⟨.polynomial 78, [28, 25, 75, 21, 27, 20, 60], ⟨568, true, (77817/250000)⟩⟩, ⟨.polynomial 91, [24, 26, 81, 37, 89, 12, 59], ⟨56, true, (2303/12500)⟩⟩, ⟨.polynomial 79, [15, 88, 7], ⟨34, true, (397209/1000000)⟩⟩, ⟨.polynomial 36, [16, 47, 81], ⟨13, true, (384503/1000000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (384503/1000000)⟩, ⟨34, true, (397209/1000000)⟩, ⟨56, true, (2303/12500)⟩, ⟨568, true, (77817/250000)⟩, ⟨178, true, (156419/1000000)⟩, ⟨168, true, (195437/1000000)⟩, ⟨578, true, (172727/1000000)⟩, ⟨257, true, (127407/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [90, 87, 24], ⟨48, true, (3873/10000)⟩⟩, ⟨.polynomial 92, [3, 88, 4], ⟨58, true, (147127/250000)⟩⟩, ⟨.polynomial 39, [91, 22, 78], ⟨59, true, (92283/250000)⟩⟩, ⟨.polynomial 40, [51, 90, 8], ⟨18, true, (92669/200000)⟩⟩, ⟨.polynomial 80, [91, 16, 33], ⟨89, true, (764867/1000000)⟩⟩, ⟨.polynomial 80, [92, 17, 72], ⟨689, false, (21421/40000)⟩⟩, ⟨.polynomial 93, [26, 73, 80], ⟨78, false, (600363/1000000)⟩⟩, ⟨.polynomial 45, [59, 32, 51], ⟨278, true, (95411/200000)⟩⟩]
def state38 : List Endpoint := [⟨278, true, (95411/200000)⟩, ⟨78, false, (600363/1000000)⟩, ⟨689, false, (21421/40000)⟩, ⟨89, true, (764867/1000000)⟩, ⟨18, true, (92669/200000)⟩, ⟨59, true, (92283/250000)⟩, ⟨58, true, (147127/250000)⟩, ⟨48, true, (3873/10000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 107, [33, 22, 37], ⟨289, true, (148833/200000)⟩⟩, ⟨.polynomial 81, [17, 90, 28], ⟨349, true, (461403/1000000)⟩⟩, ⟨.polynomial 46, [33, 91, 84], ⟨389, true, (220753/500000)⟩⟩, ⟨.polynomial 82, [89, 30, 86], ⟨149, true, (288561/1000000)⟩⟩, ⟨.polynomial 47, [89, 18, 16], ⟨158, true, (211073/500000)⟩⟩, ⟨.polynomial 48, [17, 88, 87], ⟨189, true, (342419/1000000)⟩⟩, ⟨.polynomial 108, [13, 7], ⟨478, true, (160007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [88, 97, 63, 32, 35, 96, 90], ⟨679, true, (1057/10000)⟩⟩]
def state39 : List Endpoint := [⟨679, true, (1057/10000)⟩, ⟨478, true, (160007/1000000)⟩, ⟨189, true, (342419/1000000)⟩, ⟨158, true, (211073/500000)⟩, ⟨149, true, (288561/1000000)⟩, ⟨389, true, (220753/500000)⟩, ⟨349, true, (461403/1000000)⟩, ⟨289, true, (148833/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [89, 98, 64, 33, 11, 5, 2], ⟨689, true, (214103/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [86, 93, 37, 106, 109, 101, 31], ⟨267, true, (6517/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 62, 105, 65, 113, 52, 104], ⟨236, true, (133789/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [12, 63, 106, 66, 107, 94, 5], ⟨169, true, (154529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [87, 3, 32, 107, 90, 17], ⟨56, false, (158061/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [88, 4, 33, 108, 88], ⟨68, false, (200319/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [89, 5, 34, 109, 89], ⟨69, false, (355289/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [90, 6, 35, 110, 22, 44], ⟨468, true, (102229/500000)⟩⟩]
def state40 : List Endpoint := [⟨468, true, (102229/500000)⟩, ⟨69, false, (355289/1000000)⟩, ⟨68, false, (200319/1000000)⟩, ⟨56, false, (158061/500000)⟩, ⟨169, true, (154529/1000000)⟩, ⟨236, true, (133789/1000000)⟩, ⟨267, true, (6517/62500)⟩, ⟨689, true, (214103/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨468, true, (102229/500000)⟩, ⟨69, false, (355289/1000000)⟩, ⟨68, false, (200319/1000000)⟩, ⟨56, false, (158061/500000)⟩, ⟨169, true, (154529/1000000)⟩, ⟨236, true, (133789/1000000)⟩, ⟨267, true, (6517/62500)⟩, ⟨689, true, (214103/500000)⟩, ⟨679, true, (1057/10000)⟩, ⟨478, true, (160007/1000000)⟩, ⟨189, true, (342419/1000000)⟩, ⟨158, true, (211073/500000)⟩, ⟨149, true, (288561/1000000)⟩, ⟨389, true, (220753/500000)⟩, ⟨349, true, (461403/1000000)⟩, ⟨289, true, (148833/200000)⟩, ⟨278, true, (95411/200000)⟩, ⟨689, false, (21421/40000)⟩, ⟨89, true, (764867/1000000)⟩, ⟨18, true, (92669/200000)⟩, ⟨58, true, (147127/250000)⟩, ⟨48, true, (3873/10000)⟩, ⟨13, true, (384503/1000000)⟩, ⟨34, true, (397209/1000000)⟩, ⟨568, true, (77817/250000)⟩, ⟨178, true, (156419/1000000)⟩, ⟨168, true, (195437/1000000)⟩, ⟨257, true, (127407/1000000)⟩, ⟨346, true, (93807/500000)⟩, ⟨369, true, (40337/250000)⟩, ⟨356, true, (48351/250000)⟩, ⟨69, true, (24797/100000)⟩, ⟨126, true, (38253/250000)⟩, ⟨269, true, (34599/200000)⟩, ⟨589, true, (131/800)⟩, ⟨279, true, (1641/10000)⟩, ⟨489, true, (143683/1000000)⟩, ⟨378, true, (127753/500000)⟩, ⟨268, true, (147273/1000000)⟩, ⟨29, true, (112909/1000000)⟩, ⟨25, true, (35703/200000)⟩, ⟨245, true, (215057/500000)⟩, ⟨78, true, (233991/500000)⟩, ⟨15, true, (45481/125000)⟩, ⟨249, true, (28551/40000)⟩, ⟨27, true, (69237/500000)⟩, ⟨149, false, (3219038233/6250000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨389, false, (86212428390629/125500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2101204857/3906250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 31, 33, 34, 35, 36, 37, 38, 39, 42, 45, 47, 49, 50, 51, 56, 59, 61, 63, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [53, 68, 32, 5, 44, 14, 12], ⟨469, true, (7771/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [52, 0, 34, 72, 73, 70, 14], ⟨368, true, (64989/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [52, 26, 40, 72, 81, 45, 21], ⟨16, true, (22869/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [53, 27, 41, 73, 48, 78, 45], ⟨67, true, (38083/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [53, 11, 37, 42, 53], ⟨268, false, (137647/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [54, 12, 38, 43, 46, 71, 70], ⟨456, true, (51539/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [55, 66, 41, 22, 47, 72, 71], ⟨457, true, (128769/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [56, 67, 42, 23, 51, 43], ⟨479, true, (20527/200000)⟩⟩]
def state41 : List Endpoint := [⟨479, true, (20527/200000)⟩, ⟨457, true, (128769/1000000)⟩, ⟨456, true, (51539/200000)⟩, ⟨268, false, (137647/500000)⟩, ⟨67, true, (38083/250000)⟩, ⟨16, true, (22869/125000)⟩, ⟨368, true, (64989/500000)⟩, ⟨469, true, (7771/20000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [56, 68, 75, 45, 30, 27, 82], ⟨17, true, (182601/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [56, 72, 73, 2, 89, 49, 88], ⟨27, true, (27817/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [57, 73, 74, 3, 33, 87, 32], ⟨37, true, (412697/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [58, 74, 75, 4, 39, 41, 79], ⟨367, true, (126101/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [58, 73, 4, 76, 12, 38, 19], ⟨678, true, (29887/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [30, 73, 21, 0, 89, 34, 71], ⟨47, false, (434013/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [31, 74, 22, 1, 16, 68], ⟨78, false, (58607/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [32, 75, 23, 2, 46, 33], ⟨79, true, (194029/1000000)⟩⟩]
def state42 : List Endpoint := [⟨79, true, (194029/1000000)⟩, ⟨78, false, (58607/100000)⟩, ⟨47, false, (434013/1000000)⟩, ⟨678, true, (29887/125000)⟩, ⟨367, true, (126101/1000000)⟩, ⟨37, true, (412697/1000000)⟩, ⟨27, true, (27817/200000)⟩, ⟨17, true, (182601/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [33, 76, 24, 3, 11, 65], ⟨278, false, (59909/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [34, 77, 25, 4, 50, 32], ⟨279, true, (176923/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [35, 78, 26, 5, 22, 28], ⟨179, true, (94421/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 6,8, true⟩, [36, 79, 27, 6, 36], ⟨678, false, (13473/40000)⟩⟩, ⟨.polynomial 53, [26, 28], ⟨249, true, (358411/500000)⟩⟩, ⟨.polynomial 57, [97, 94, 21], ⟨48, true, (195229/500000)⟩⟩, ⟨.polynomial 58, [97, 13, 85], ⟨15, true, (368601/1000000)⟩⟩, ⟨.polynomial 96, [20, 96, 49], ⟨18, true, (471389/1000000)⟩⟩]
def state43 : List Endpoint := [⟨18, true, (471389/1000000)⟩, ⟨15, true, (368601/1000000)⟩, ⟨48, true, (195229/500000)⟩, ⟨249, true, (358411/500000)⟩, ⟨678, false, (13473/40000)⟩, ⟨179, true, (94421/1000000)⟩, ⟨279, true, (176923/1000000)⟩, ⟨278, false, (59909/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨18, true, (471389/1000000)⟩, ⟨15, true, (368601/1000000)⟩, ⟨48, true, (195229/500000)⟩, ⟨249, true, (358411/500000)⟩, ⟨678, false, (13473/40000)⟩, ⟨179, true, (94421/1000000)⟩, ⟨279, true, (176923/1000000)⟩, ⟨278, false, (59909/100000)⟩, ⟨79, true, (194029/1000000)⟩, ⟨78, false, (58607/100000)⟩, ⟨47, false, (434013/1000000)⟩, ⟨678, true, (29887/125000)⟩, ⟨367, true, (126101/1000000)⟩, ⟨37, true, (412697/1000000)⟩, ⟨27, true, (27817/200000)⟩, ⟨17, true, (182601/1000000)⟩, ⟨457, true, (128769/1000000)⟩, ⟨456, true, (51539/200000)⟩, ⟨67, true, (38083/250000)⟩, ⟨16, true, (22869/125000)⟩, ⟨368, true, (64989/500000)⟩, ⟨469, true, (7771/20000)⟩, ⟨69, false, (355289/1000000)⟩, ⟨56, false, (158061/500000)⟩, ⟨169, true, (154529/1000000)⟩, ⟨236, true, (133789/1000000)⟩, ⟨267, true, (6517/62500)⟩, ⟨679, true, (1057/10000)⟩, ⟨478, true, (160007/1000000)⟩, ⟨158, true, (211073/500000)⟩, ⟨389, true, (220753/500000)⟩, ⟨689, false, (21421/40000)⟩, ⟨58, true, (147127/250000)⟩, ⟨178, true, (156419/1000000)⟩, ⟨257, true, (127407/1000000)⟩, ⟨369, true, (40337/250000)⟩, ⟨69, true, (24797/100000)⟩, ⟨269, true, (34599/200000)⟩, ⟨589, true, (131/800)⟩, ⟨268, true, (147273/1000000)⟩, ⟨29, true, (112909/1000000)⟩, ⟨149, false, (3219038233/6250000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 25, 27, 28, 29, 30, 32, 33, 35, 37, 41, 44, 49, 51, 53, 55, 57, 58, 62, 63, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 59, [18, 64, 11], ⟨78, true, (121107/250000)⟩⟩, ⟨.polynomial 83, [0, 9, 54], ⟨89, true, (771457/1000000)⟩⟩, ⟨.polynomial 83, [49, 1, 55], ⟨79, false, (299067/1000000)⟩⟩, ⟨.polynomial 84, [28, 29, 15], ⟨237, true, (182081/500000)⟩⟩, ⟨.polynomial 61, [29, 41, 39], ⟨239, true, (117033/250000)⟩⟩, ⟨.polynomial 0, [67, 66, 22], ⟨245, true, (88739/200000)⟩⟩, ⟨.polynomial 62, [40, 12, 60], ⟨259, true, (39733/100000)⟩⟩, ⟨.polynomial 98, [33, 46, 18], ⟨278, true, (490641/1000000)⟩⟩]
def state44 : List Endpoint := [⟨278, true, (490641/1000000)⟩, ⟨259, true, (39733/100000)⟩, ⟨245, true, (88739/200000)⟩, ⟨239, true, (117033/250000)⟩, ⟨237, true, (182081/500000)⟩, ⟨79, false, (299067/1000000)⟩, ⟨89, true, (771457/1000000)⟩, ⟨78, true, (121107/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 99, [0, 14, 61], ⟨289, true, (190141/250000)⟩⟩, ⟨.polynomial 64, [25, 65, 64], ⟨145, true, (314769/1000000)⟩⟩, ⟨.polynomial 109, [43, 15, 63], ⟨189, true, (2149/6250)⟩⟩, ⟨.polynomial 67, [22, 38, 64], ⟨689, true, (109449/250000)⟩⟩, ⟨.polynomial 110, [82, 5, 52, 6, 57], ⟨25, true, (183631/1000000)⟩⟩, ⟨.polynomial 111, [39, 4, 52, 19, 20], ⟨269, true, (175869/1000000)⟩⟩, ⟨.polynomial 85, [82, 2, 78, 0, 36], ⟨268, true, (20079/125000)⟩⟩, ⟨.polynomial 68, [82, 3, 79, 36, 37], ⟨468, true, (216303/1000000)⟩⟩]
def state45 : List Endpoint := [⟨468, true, (216303/1000000)⟩, ⟨268, true, (20079/125000)⟩, ⟨269, true, (175869/1000000)⟩, ⟨25, true, (183631/1000000)⟩, ⟨689, true, (109449/250000)⟩, ⟨189, true, (2149/6250)⟩, ⟨145, true, (314769/1000000)⟩, ⟨289, true, (190141/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 101, [42, 4, 1, 43, 20], ⟨269, true, (92969/500000)⟩⟩, ⟨.polynomial 86, [30, 70, 16, 76, 14], ⟨378, true, (4359/15625)⟩⟩, ⟨.polynomial 112, [33, 46, 17, 74, 28], ⟨178, true, (85561/500000)⟩⟩, ⟨.polynomial 102, [45, 72, 11, 46, 23], ⟨279, true, (182759/1000000)⟩⟩, ⟨.polynomial 69, [22, 58, 18, 78, 70], ⟨489, true, (154801/1000000)⟩⟩, ⟨.polynomial 88, [57, 74, 19, 48, 52], ⟨79, true, (19533/100000)⟩⟩, ⟨.polynomial 113, [25, 10, 5, 1, 65], ⟨469, true, (390881/1000000)⟩⟩, ⟨.polynomial 70, [26, 76, 3, 2, 66], ⟨479, true, (21667/200000)⟩⟩]
def state46 : List Endpoint := [⟨479, true, (21667/200000)⟩, ⟨469, true, (390881/1000000)⟩, ⟨79, true, (19533/100000)⟩, ⟨489, true, (154801/1000000)⟩, ⟨279, true, (182759/1000000)⟩, ⟨178, true, (85561/500000)⟩, ⟨378, true, (4359/15625)⟩, ⟨269, true, (92969/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 114, [48, 77, 13, 51, 55], ⟨179, true, (94701/1000000)⟩⟩, ⟨.polynomial 115, [21, 89, 7, 93, 88, 43, 32], ⟨36, true, (24697/200000)⟩⟩, ⟨.polynomial 72, [16, 90, 55, 93, 84, 45, 49], ⟨148, true, (54123/200000)⟩⟩, ⟨.polynomial 104, [17, 26, 0, 93, 85, 42, 37], ⟨158, true, (448447/1000000)⟩⟩, ⟨.polynomial 89, [86, 6, 7, 94, 85, 27, 38], ⟨589, true, (44707/250000)⟩⟩, ⟨.polynomial 105, [30, 14, 1, 97, 29, 90, 79], ⟨126, true, (3303/20000)⟩⟩, ⟨.polynomial 75, [94, 10, 18, 44, 28, 56, 37], ⟨69, true, (132141/500000)⟩⟩, ⟨.polynomial 106, [32, 51, 3, 5, 63, 91, 79], ⟨356, true, (104927/500000)⟩⟩]
def state47 : List Endpoint := [⟨356, true, (104927/500000)⟩, ⟨69, true, (132141/500000)⟩, ⟨126, true, (3303/20000)⟩, ⟨589, true, (44707/250000)⟩, ⟨158, true, (448447/1000000)⟩, ⟨148, true, (54123/200000)⟩, ⟨36, true, (24697/200000)⟩, ⟨179, true, (94701/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨356, true, (104927/500000)⟩, ⟨69, true, (132141/500000)⟩, ⟨126, true, (3303/20000)⟩, ⟨589, true, (44707/250000)⟩, ⟨36, true, (24697/200000)⟩, ⟨179, true, (94701/1000000)⟩, ⟨479, true, (21667/200000)⟩, ⟨469, true, (390881/1000000)⟩, ⟨79, true, (19533/100000)⟩, ⟨489, true, (154801/1000000)⟩, ⟨279, true, (182759/1000000)⟩, ⟨178, true, (85561/500000)⟩, ⟨378, true, (4359/15625)⟩, ⟨269, true, (92969/500000)⟩, ⟨468, true, (216303/1000000)⟩, ⟨268, true, (20079/125000)⟩, ⟨25, true, (183631/1000000)⟩, ⟨689, true, (109449/250000)⟩, ⟨289, true, (190141/250000)⟩, ⟨259, true, (39733/100000)⟩, ⟨245, true, (88739/200000)⟩, ⟨239, true, (117033/250000)⟩, ⟨237, true, (182081/500000)⟩, ⟨89, true, (771457/1000000)⟩, ⟨78, true, (121107/250000)⟩, ⟨15, true, (368601/1000000)⟩, ⟨278, false, (59909/100000)⟩, ⟨78, false, (58607/100000)⟩, ⟨678, true, (29887/125000)⟩, ⟨27, true, (27817/200000)⟩, ⟨67, true, (38083/250000)⟩, ⟨16, true, (22869/125000)⟩, ⟨169, true, (154529/1000000)⟩, ⟨267, true, (6517/62500)⟩, ⟨389, true, (220753/500000)⟩, ⟨149, false, (3219038233/6250000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 25, 26, 27, 28, 30, 31, 33, 39, 41, 43, 46, 50, 51, 56, 58, 62, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 116, [15, 49, 17, 20, 13, 50, 37], ⟨456, true, (258391/1000000)⟩⟩, ⟨.polynomial 76, [56, 8, 35, 55, 22, 15, 38], ⟨346, true, (101923/500000)⟩⟩, ⟨.polynomial 34, [57, 34, 36, 4, 20, 54, 42], ⟨168, true, (41971/200000)⟩⟩, ⟨.polynomial 78, [23, 20, 52, 18, 22, 17, 42], ⟨568, true, (84179/250000)⟩⟩, ⟨.polynomial 91, [20, 21, 57, 27, 64, 7, 41], ⟨56, true, (3851/20000)⟩⟩, ⟨.polynomial 37, [64, 61, 19], ⟨48, true, (402303/1000000)⟩⟩, ⟨.polynomial 92, [1, 62, 2], ⟨58, true, (311133/500000)⟩⟩, ⟨.polynomial 40, [38, 63, 4], ⟨18, true, (485807/1000000)⟩⟩]
def state48 : List Endpoint := [⟨18, true, (485807/1000000)⟩, ⟨58, true, (311133/500000)⟩, ⟨48, true, (402303/1000000)⟩, ⟨56, true, (3851/20000)⟩, ⟨568, true, (84179/250000)⟩, ⟨168, true, (41971/200000)⟩, ⟨346, true, (101923/500000)⟩, ⟨456, true, (258391/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 80, [64, 9, 25], ⟨89, true, (397539/500000)⟩⟩, ⟨.polynomial 80, [65, 10, 50], ⟨689, false, (519213/1000000)⟩⟩, ⟨.polynomial 42, [64, 63, 9], ⟨245, true, (444391/1000000)⟩⟩, ⟨.polynomial 45, [44, 26, 39], ⟨278, true, (63/125)⟩⟩, ⟨.polynomial 107, [27, 25, 29], ⟨289, true, (392183/500000)⟩⟩, ⟨.polynomial 46, [25, 64, 58], ⟨389, true, (29061/62500)⟩⟩, ⟨.polynomial 48, [25, 19, 59], ⟨189, true, (358823/1000000)⟩⟩, ⟨.polynomial 108, [9, 42], ⟨478, true, (85913/500000)⟩⟩]
def state49 : List Endpoint := [⟨478, true, (85913/500000)⟩, ⟨189, true, (358823/1000000)⟩, ⟨389, true, (29061/62500)⟩, ⟨289, true, (392183/500000)⟩, ⟨278, true, (63/125)⟩, ⟨245, true, (444391/1000000)⟩, ⟨689, false, (519213/1000000)⟩, ⟨89, true, (397539/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [60, 68, 47, 20, 40, 28, 27], ⟨678, true, (245167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [61, 69, 48, 21, 25, 68, 22], ⟨679, true, (107737/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [62, 70, 49, 22, 9, 4, 3], ⟨689, true, (224861/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [61, 65, 27, 77, 79, 72, 32], ⟨267, true, (6631/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [47, 3, 76, 50, 82, 42, 75], ⟨236, true, (136029/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [62, 2, 22, 77, 62], ⟨69, false, (333773/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [63, 3, 23, 78, 16, 31], ⟨468, true, (222843/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [64, 4, 24, 79, 16, 26], ⟨568, true, (169127/500000)⟩⟩]
def state50 : List Endpoint := [⟨568, true, (169127/500000)⟩, ⟨468, true, (222843/1000000)⟩, ⟨69, false, (333773/1000000)⟩, ⟨236, true, (136029/1000000)⟩, ⟨267, true, (6631/62500)⟩, ⟨689, true, (224861/500000)⟩, ⟨679, true, (107737/1000000)⟩, ⟨678, true, (245167/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨568, true, (169127/500000)⟩, ⟨468, true, (222843/1000000)⟩, ⟨69, false, (333773/1000000)⟩, ⟨236, true, (136029/1000000)⟩, ⟨267, true, (6631/62500)⟩, ⟨689, true, (224861/500000)⟩, ⟨679, true, (107737/1000000)⟩, ⟨678, true, (245167/1000000)⟩, ⟨478, true, (85913/500000)⟩, ⟨289, true, (392183/500000)⟩, ⟨278, true, (63/125)⟩, ⟨245, true, (444391/1000000)⟩, ⟨689, false, (519213/1000000)⟩, ⟨89, true, (397539/500000)⟩, ⟨18, true, (485807/1000000)⟩, ⟨48, true, (402303/1000000)⟩, ⟨168, true, (41971/200000)⟩, ⟨346, true, (101923/500000)⟩, ⟨356, true, (104927/500000)⟩, ⟨69, true, (132141/500000)⟩, ⟨179, true, (94701/1000000)⟩, ⟨479, true, (21667/200000)⟩, ⟨279, true, (182759/1000000)⟩, ⟨268, true, (20079/125000)⟩, ⟨78, true, (121107/250000)⟩, ⟨15, true, (368601/1000000)⟩, ⟨278, false, (59909/100000)⟩, ⟨27, true, (27817/200000)⟩, ⟨149, false, (3219038233/6250000000)⟩, ⟨145, false, (137526979/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18, 21, 22, 24, 25, 29, 30, 34, 39, 48, 49, 50, 53, 59, 60, 61, 62, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [31, 0, 23, 41, 48, 25, 14], ⟨16, true, (190783/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [32, 1, 24, 42, 28, 46, 25], ⟨67, true, (77959/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [28, 9, 25, 6, 24, 11], ⟨269, true, (18791/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [33, 8, 0, 26, 33], ⟨268, false, (238863/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [34, 9, 1, 27, 34], ⟨269, false, (266141/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [35, 39, 27, 15, 16, 43, 42], ⟨457, true, (32571/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [35, 41, 42, 0, 23, 24, 46], ⟨367, true, (2057/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [35, 27, 28, 43, 8, 23, 12], ⟨678, true, (51111/200000)⟩⟩]
def state51 : List Endpoint := [⟨678, true, (51111/200000)⟩, ⟨367, true, (2057/15625)⟩, ⟨457, true, (32571/250000)⟩, ⟨269, false, (266141/1000000)⟩, ⟨268, false, (238863/1000000)⟩, ⟨269, true, (18791/100000)⟩, ⟨67, true, (77959/500000)⟩, ⟨16, true, (190783/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [20, 42, 14, 0, 54, 23, 40], ⟨47, false, (413427/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [21, 43, 15, 1, 8, 23, 53], ⟨17, true, (96011/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [22, 44, 16, 2, 53, 12], ⟨67, false, (185433/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [23, 45, 17, 3, 30, 24], ⟨79, true, (53079/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [24, 46, 18, 4, 8, 42], ⟨278, false, (580411/1000000)⟩⟩, ⟨.polynomial 96, [12, 56, 29], ⟨18, true, (246819/500000)⟩⟩, ⟨.polynomial 59, [12, 57, 6], ⟨78, true, (504473/1000000)⟩⟩, ⟨.polynomial 83, [0, 3, 49], ⟨89, true, (809789/1000000)⟩⟩]
def state52 : List Endpoint := [⟨89, true, (809789/1000000)⟩, ⟨78, true, (504473/1000000)⟩, ⟨18, true, (246819/500000)⟩, ⟨278, false, (580411/1000000)⟩, ⟨79, true, (53079/250000)⟩, ⟨67, false, (185433/1000000)⟩, ⟨17, true, (96011/500000)⟩, ⟨47, false, (413427/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨89, true, (809789/1000000)⟩, ⟨78, true, (504473/1000000)⟩, ⟨18, true, (246819/500000)⟩, ⟨278, false, (580411/1000000)⟩, ⟨67, false, (185433/1000000)⟩, ⟨17, true, (96011/500000)⟩, ⟨47, false, (413427/1000000)⟩, ⟨678, true, (51111/200000)⟩, ⟨367, true, (2057/15625)⟩, ⟨269, false, (266141/1000000)⟩, ⟨67, true, (77959/500000)⟩, ⟨69, false, (333773/1000000)⟩, ⟨236, true, (136029/1000000)⟩, ⟨267, true, (6631/62500)⟩, ⟨679, true, (107737/1000000)⟩, ⟨478, true, (85913/500000)⟩, ⟨69, true, (132141/500000)⟩, ⟨268, true, (20079/125000)⟩, ⟨289, false, (220/251)⟩, ⟨49, false, (52748404069/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 14, 18, 19, 20, 22, 24, 35, 39, 46, 48, 49, 50, 52, 55, 56, 58, 59, 60, 62, 63, 64] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 84, [12, 13, 8], ⟨237, true, (373773/1000000)⟩⟩, ⟨.polynomial 98, [14, 18, 8], ⟨278, true, (522283/1000000)⟩⟩, ⟨.polynomial 98, [5, 15, 19], ⟨678, false, (313683/1000000)⟩⟩, ⟨.polynomial 99, [21, 1, 24], ⟨279, false, (65303/250000)⟩⟩, ⟨.polynomial 67, [11, 18, 25], ⟨689, true, (114073/250000)⟩⟩, ⟨.polynomial 117, [34, 19, 21, 18, 9], ⟨269, true, (102621/500000)⟩⟩, ⟨.polynomial 85, [35, 1, 32, 0, 17], ⟨268, true, (46081/250000)⟩⟩, ⟨.polynomial 101, [20, 2, 0, 21, 4], ⟨269, true, (217637/1000000)⟩⟩]
def state53 : List Endpoint := [⟨269, true, (217637/1000000)⟩, ⟨268, true, (46081/250000)⟩, ⟨269, true, (102621/500000)⟩, ⟨689, true, (114073/250000)⟩, ⟨279, false, (65303/250000)⟩, ⟨678, false, (313683/1000000)⟩, ⟨278, true, (522283/1000000)⟩, ⟨237, true, (373773/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 101, [21, 3, 1, 22, 17], ⟨678, true, (51303/200000)⟩⟩, ⟨.polynomial 112, [14, 24, 10, 31, 15], ⟨178, true, (193287/1000000)⟩⟩, ⟨.polynomial 118, [20, 31, 11, 24, 7], ⟨79, true, (219491/1000000)⟩⟩, ⟨.polynomial 119, [10, 32, 9, 34, 7], ⟨378, true, (12761/40000)⟩⟩, ⟨.polynomial 120, [25, 14, 3, 42, 5, 17, 15], ⟨16, true, (192317/1000000)⟩⟩, ⟨.polynomial 115, [12, 39, 1, 42, 38, 23, 16], ⟨36, true, (13599/100000)⟩⟩, ⟨.polynomial 121, [36, 40, 4, 42, 29, 1, 18], ⟨148, true, (160893/500000)⟩⟩, ⟨.polynomial 122, [37, 15, 30, 42, 0, 4, 34], ⟨178, true, (193391/1000000)⟩⟩]
def state54 : List Endpoint := [⟨178, true, (193391/1000000)⟩, ⟨148, true, (160893/500000)⟩, ⟨36, true, (13599/100000)⟩, ⟨16, true, (192317/1000000)⟩, ⟨378, true, (12761/40000)⟩, ⟨79, true, (219491/1000000)⟩, ⟨178, true, (193287/1000000)⟩, ⟨678, true, (51303/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨178, true, (193391/1000000)⟩, ⟨36, true, (13599/100000)⟩, ⟨16, true, (192317/1000000)⟩, ⟨378, true, (12761/40000)⟩, ⟨678, true, (51303/200000)⟩, ⟨269, true, (217637/1000000)⟩, ⟨268, true, (46081/250000)⟩, ⟨67, true, (77959/500000)⟩, ⟨679, true, (107737/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 2, 3, 4, 7, 8, 9, 26, 30, 34, 36, 37, 40, 42] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 123, [7, 13, 4], ⟨78, true, (505433/1000000)⟩⟩, ⟨.polynomial 107, [7, 6, 10], ⟨689, false, (237267/500000)⟩⟩, ⟨.polynomial 124, [10, 0, 13], ⟨678, false, (273797/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [13, 15, 5, 4, 2, 6, 3], ⟨678, true, (27397/100000)⟩⟩]
def state55 : List Endpoint := [⟨678, true, (27397/100000)⟩, ⟨678, false, (273797/1000000)⟩, ⟨689, false, (237267/500000)⟩, ⟨78, true, (505433/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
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
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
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
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 0) (u := 1) (low := (27397/100000)) (high := (273797/1000000))
    hstate55 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmmppmmpmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hBFP hCQS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmppmmpmpmp
