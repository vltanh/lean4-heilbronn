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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmpmpm

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpmpmp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1344414379/12550000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-231765081829/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((15741307/625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 4 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-756366405527/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((3855374579931/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-557668916097/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-3647384447/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5361814187051/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2644501179931/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨156, false, (8150874617/12600200000)⟩, ⟨469, false, (8379604893/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12992581853/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (52167816973/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (1665587067331/2510000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (18102141364413/62750000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (331219283/3150050000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (31977477/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113688911/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (20975365125899/62750000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (8379604893/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((8379604893/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (12992581853/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((12992581853/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52167816973/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52167816973/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (1048784285449/2008000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((1048784285449/2008000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52125441647/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52125441647/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (1665587067331/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((1665587067331/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (18102141364413/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-18102141364413/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (331219283/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-331219283/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (31977477/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-31977477/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (113688911/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-113688911/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (20975365125899/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-20975365125899/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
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
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [22, 74, 67], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [56, 51, 38], ⟨245, true, (291147/1000000)⟩⟩, ⟨.polynomial 2, [78, 64, 75, 69, 17], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [64, 56, 61, 59, 8], ⟨234, true, (109279/1000000)⟩⟩, ⟨.polynomial 4, [60, 54, 59, 55, 13], ⟨126, true, (4331/31250)⟩⟩, ⟨.polynomial 5, [60, 53, 57, 55, 14], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [86, 49, 82, 64, 18], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [83, 49, 4, 51, 28], ⟨356, true, (88753/500000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (88753/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (4331/31250)⟩, ⟨234, true, (109279/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨245, true, (291147/1000000)⟩, ⟨356, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [52, 48, 51, 50, 7], ⟨138, true, (22217/200000)⟩⟩, ⟨.polynomial 9, [85, 37, 75, 1, 25], ⟨357, true, (77589/500000)⟩⟩, ⟨.polynomial 10, [88, 43, 74, 66, 29], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [86, 40, 75, 55, 28], ⟨139, true, (55561/500000)⟩⟩, ⟨.polynomial 12, [5, 48, 77, 57, 30], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [65, 42, 2, 48, 19], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [58, 76, 46, 7, 56, 79, 28], ⟨356, true, (184669/1000000)⟩⟩, ⟨.polynomial 15, [40, 11, 54, 71, 3, 69, 22], ⟨137, true, (120603/1000000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (120603/1000000)⟩, ⟨356, true, (184669/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (55561/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (77589/500000)⟩, ⟨138, true, (22217/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [91, 66, 58, 95, 13, 67, 28], ⟨16, true, (114747/1000000)⟩⟩, ⟨.polynomial 17, [87, 8, 79, 63, 85, 59, 38], ⟨468, true, (14849/125000)⟩⟩, ⟨.polynomial 18, [85, 9, 80, 62, 83, 60, 39], ⟨568, true, (2707/12500)⟩⟩, ⟨.polynomial 19, [17, 61, 69, 65, 74, 63, 30], ⟨456, true, (176659/1000000)⟩⟩, ⟨.polynomial 20, [75, 4, 67, 66, 74, 62, 31], ⟨467, true, (120133/1000000)⟩⟩, ⟨.polynomial 21, [100, 60, 70, 93, 87, 78, 23], ⟨27, true, (6461/62500)⟩⟩, ⟨.polynomial 22, [81, 8, 61, 78, 79, 56, 26], ⟨279, true, (26869/200000)⟩⟩, ⟨.polynomial 23, [10, 86, 88, 64, 16, 51, 45], ⟨678, true, (47159/500000)⟩⟩]
def state2 : List Endpoint := [⟨678, true, (47159/500000)⟩, ⟨279, true, (26869/200000)⟩, ⟨27, true, (6461/62500)⟩, ⟨467, true, (120133/1000000)⟩, ⟨456, true, (176659/1000000)⟩, ⟨568, true, (2707/12500)⟩, ⟨468, true, (14849/125000)⟩, ⟨16, true, (114747/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [80, 48, 10, 71, 13, 3, 31], ⟨167, true, (97327/1000000)⟩⟩, ⟨.polynomial 25, [81, 49, 59, 19, 79, 51, 26], ⟨127, true, (30881/200000)⟩⟩, ⟨.polynomial 26, [4, 92, 75], ⟨25, true, (9043/31250)⟩⟩, ⟨.polynomial 27, [49, 93, 17], ⟨37, false, (628317/1000000)⟩⟩, ⟨.polynomial 28, [25, 11, 70], ⟨13, true, (155493/500000)⟩⟩, ⟨.polynomial 29, [26, 92, 70], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 30, [100, 92, 12], ⟨48, true, (38099/125000)⟩⟩, ⟨.polynomial 31, [91, 81, 16], ⟨235, true, (370669/1000000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (370669/1000000)⟩, ⟨48, true, (38099/125000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨13, true, (155493/500000)⟩, ⟨37, false, (628317/1000000)⟩, ⟨25, true, (9043/31250)⟩, ⟨127, true, (30881/200000)⟩, ⟨167, true, (97327/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨235, true, (370669/1000000)⟩, ⟨48, true, (38099/125000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨13, true, (155493/500000)⟩, ⟨37, false, (628317/1000000)⟩, ⟨25, true, (9043/31250)⟩, ⟨127, true, (30881/200000)⟩, ⟨167, true, (97327/1000000)⟩, ⟨678, true, (47159/500000)⟩, ⟨279, true, (26869/200000)⟩, ⟨467, true, (120133/1000000)⟩, ⟨456, true, (176659/1000000)⟩, ⟨568, true, (2707/12500)⟩, ⟨356, true, (184669/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (55561/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (77589/500000)⟩, ⟨138, true, (22217/200000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (4331/31250)⟩, ⟨36, true, (103239/1000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (12992581853/15750250000)⟩, ⟨128, false, (52167816973/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (1665587067331/2510000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (18102141364413/62750000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31977477/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113688911/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 25, 27, 29, 32, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 59, 60, 61, 62, 63, 66, 67, 68, 70, 71, 73, 74, 76, 77, 78, 79, 81, 82, 84, 87, 88, 90, 94, 95, 96, 98, 99, 101, 102, 103, 108, 109, 110, 112] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [63, 61, 11], ⟨245, true, (362659/1000000)⟩⟩, ⟨.polynomial 33, [64, 60, 11], ⟨247, true, (306133/1000000)⟩⟩, ⟨.polynomial 34, [62, 8, 50], ⟨125, true, (68081/200000)⟩⟩, ⟨.polynomial 35, [52, 13, 10], ⟨146, true, (15523/50000)⟩⟩, ⟨.polynomial 36, [5, 47], ⟨248, true, (21417/200000)⟩⟩, ⟨.polynomial 37, [8, 9], ⟨17, true, (119981/1000000)⟩⟩, ⟨.polynomial 38, [50, 42], ⟨59, true, (136553/1000000)⟩⟩, ⟨.polynomial 39, [7, 36], ⟨234, true, (120657/1000000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (120657/1000000)⟩, ⟨59, true, (136553/1000000)⟩, ⟨17, true, (119981/1000000)⟩, ⟨248, true, (21417/200000)⟩, ⟨146, true, (15523/50000)⟩, ⟨125, true, (68081/200000)⟩, ⟨247, true, (306133/1000000)⟩, ⟨245, true, (362659/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 21, 78, 30, 9, 65, 59], ⟨468, true, (68811/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 22, 79, 31, 77, 25, 55], ⟨169, true, (6173/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 28, 79, 12, 78, 26, 56], ⟨179, true, (47461/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [47, 56, 78, 80, 85, 24], ⟨357, true, (156453/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [47, 24, 78, 82, 86, 32], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [48, 25, 79, 83, 90, 13, 78], ⟨236, true, (122461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [49, 26, 80, 84, 56, 29], ⟨356, false, (473389/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [50, 27, 81, 85, 49, 62], ⟨168, false, (201399/500000)⟩⟩]
def state5 : List Endpoint := [⟨168, false, (201399/500000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨236, true, (122461/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨357, true, (156453/1000000)⟩, ⟨179, true, (47461/500000)⟩, ⟨169, true, (6173/62500)⟩, ⟨468, true, (68811/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 71, 37, 2, 25, 69, 5], ⟨679, true, (49591/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [47, 71, 76, 3, 93, 20, 11], ⟨16, true, (132963/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [47, 29, 79, 81, 82, 15], ⟨126, true, (139419/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [48, 30, 80, 82, 47, 71], ⟨146, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [49, 31, 81, 83, 47, 70], ⟨469, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [49, 17, 2, 84, 86, 78, 40], ⟨368, true, (47459/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [50, 71, 28, 20, 55, 53], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [51, 72, 29, 21, 15, 81], ⟨347, true, (171001/1000000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (171001/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (47459/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨126, true, (139419/1000000)⟩, ⟨16, true, (132963/1000000)⟩, ⟨679, true, (49591/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [52, 73, 30, 22, 86, 38], ⟨479, true, (53883/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [49, 0, 78, 1, 28, 98, 93], ⟨17, true, (142447/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 1, 79, 2, 81, 22, 16], ⟨167, true, (118711/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 0, 37, 76, 77, 73, 71], ⟨579, true, (6037/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [7, 11, 3, 38, 92, 9, 45], ⟨127, true, (198749/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [52, 2, 74, 77, 34, 105, 104], ⟨27, true, (129037/1000000)⟩⟩, ⟨.polynomial 40, [75, 38], ⟨58, true, (86771/125000)⟩⟩, ⟨.polynomial 41, [90, 4], ⟨124, true, (718561/1000000)⟩⟩]
def state7 : List Endpoint := [⟨124, true, (718561/1000000)⟩, ⟨58, true, (86771/125000)⟩, ⟨27, true, (129037/1000000)⟩, ⟨127, true, (198749/1000000)⟩, ⟨579, true, (6037/50000)⟩, ⟨167, true, (118711/1000000)⟩, ⟨17, true, (142447/1000000)⟩, ⟨479, true, (53883/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨124, true, (718561/1000000)⟩, ⟨58, true, (86771/125000)⟩, ⟨27, true, (129037/1000000)⟩, ⟨127, true, (198749/1000000)⟩, ⟨579, true, (6037/50000)⟩, ⟨167, true, (118711/1000000)⟩, ⟨17, true, (142447/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (47459/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨126, true, (139419/1000000)⟩, ⟨16, true, (132963/1000000)⟩, ⟨679, true, (49591/500000)⟩, ⟨168, false, (201399/500000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨236, true, (122461/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨357, true, (156453/1000000)⟩, ⟨179, true, (47461/500000)⟩, ⟨468, true, (68811/500000)⟩, ⟨59, true, (136553/1000000)⟩, ⟨248, true, (21417/200000)⟩, ⟨247, true, (306133/1000000)⟩, ⟨245, true, (362659/1000000)⟩, ⟨279, true, (26869/200000)⟩, ⟨467, true, (120133/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨349, false, (12992581853/15750250000)⟩, ⟨128, false, (52167816973/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (1665587067331/2510000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31977477/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113688911/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 30, 31, 41, 42, 46, 47, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 109] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [59, 13], ⟨249, true, (87379/125000)⟩⟩, ⟨.polynomial 43, [3, 68, 61], ⟨25, true, (315037/1000000)⟩⟩, ⟨.polynomial 44, [19, 14, 57], ⟨13, true, (330539/1000000)⟩⟩, ⟨.polynomial 45, [20, 68, 57], ⟨37, true, (18161/62500)⟩⟩, ⟨.polynomial 46, [73, 10, 54], ⟨14, true, (328447/1000000)⟩⟩, ⟨.polynomial 47, [75, 69, 25], ⟨48, true, (161811/500000)⟩⟩, ⟨.polynomial 48, [22, 17, 61], ⟨123, true, (1109/3125)⟩⟩, ⟨.polynomial 49, [67, 10, 56], ⟨125, true, (384749/1000000)⟩⟩]
def state8 : List Endpoint := [⟨125, true, (384749/1000000)⟩, ⟨123, true, (1109/3125)⟩, ⟨48, true, (161811/500000)⟩, ⟨14, true, (328447/1000000)⟩, ⟨37, true, (18161/62500)⟩, ⟨13, true, (330539/1000000)⟩, ⟨25, true, (315037/1000000)⟩, ⟨249, true, (87379/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [68, 33, 12], ⟨259, true, (69617/200000)⟩⟩, ⟨.polynomial 51, [59, 35, 14], ⟨146, true, (82961/250000)⟩⟩, ⟨.polynomial 52, [59, 57, 15], ⟨156, true, (304711/1000000)⟩⟩, ⟨.polynomial 53, [58, 15, 24], ⟨569, true, (156461/500000)⟩⟩, ⟨.polynomial 54, [83, 78, 9, 33, 55], ⟨15, true, (132561/1000000)⟩⟩, ⟨.polynomial 3, [6, 35, 76, 13, 43], ⟨234, true, (126597/1000000)⟩⟩, ⟨.polynomial 4, [14, 75, 76, 6, 48], ⟨126, true, (148707/1000000)⟩⟩, ⟨.polynomial 5, [77, 6, 14, 76, 49], ⟨269, true, (141133/1000000)⟩⟩]
def state9 : List Endpoint := [⟨269, true, (141133/1000000)⟩, ⟨126, true, (148707/1000000)⟩, ⟨234, true, (126597/1000000)⟩, ⟨15, true, (132561/1000000)⟩, ⟨569, true, (156461/500000)⟩, ⟨156, true, (304711/1000000)⟩, ⟨146, true, (82961/250000)⟩, ⟨259, true, (69617/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [89, 44, 87, 79, 52], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 8, [73, 25, 45, 72, 32], ⟨138, true, (3793/31250)⟩⟩, ⟨.polynomial 10, [90, 45, 84, 18, 60], ⟨129, true, (100817/1000000)⟩⟩, ⟨.polynomial 11, [16, 67, 85, 75, 59], ⟨139, true, (23677/200000)⟩⟩, ⟨.polynomial 12, [3, 72, 21, 77, 61], ⟨358, true, (24453/250000)⟩⟩, ⟨.polynomial 13, [20, 69, 2, 72, 52], ⟨149, true, (98787/1000000)⟩⟩, ⟨.polynomial 55, [77, 23, 30, 9, 4, 90, 67], ⟨168, true, (25329/200000)⟩⟩, ⟨.polynomial 14, [79, 87, 12, 6, 78, 24, 60], ⟨356, true, (47061/250000)⟩⟩]
def state10 : List Endpoint := [⟨356, true, (47061/250000)⟩, ⟨168, true, (25329/200000)⟩, ⟨149, true, (98787/1000000)⟩, ⟨358, true, (24453/250000)⟩, ⟨139, true, (23677/200000)⟩, ⟨129, true, (100817/1000000)⟩, ⟨138, true, (3793/31250)⟩, ⟨38, true, (97783/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [43, 10, 77, 24, 4, 47, 56], ⟨137, true, (131301/1000000)⟩⟩, ⟨.polynomial 16, [22, 86, 80, 23, 42, 17, 61], ⟨16, true, (8323/62500)⟩⟩, ⟨.polynomial 18, [94, 8, 90, 82, 27, 81, 70], ⟨568, true, (110467/500000)⟩⟩, ⟨.polynomial 19, [51, 82, 88, 85, 89, 83, 62], ⟨456, true, (11671/62500)⟩⟩, ⟨.polynomial 20, [90, 3, 87, 86, 51, 83, 63], ⟨467, true, (15683/125000)⟩⟩, ⟨.polynomial 56, [88, 7, 42, 29, 13, 79, 39], ⟨279, true, (150071/1000000)⟩⟩, ⟨.polynomial 57, [87, 15, 52, 85, 93, 20, 44], ⟨234, true, (33919/250000)⟩⟩, ⟨.polynomial 58, [55, 50, 82, 34, 22, 81, 63], ⟨157, true, (6081/62500)⟩⟩]
def state11 : List Endpoint := [⟨157, true, (6081/62500)⟩, ⟨234, true, (33919/250000)⟩, ⟨279, true, (150071/1000000)⟩, ⟨467, true, (15683/125000)⟩, ⟨456, true, (11671/62500)⟩, ⟨568, true, (110467/500000)⟩, ⟨16, true, (8323/62500)⟩, ⟨137, true, (131301/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [11, 97, 33, 86, 15, 79, 77], ⟨678, true, (94407/1000000)⟩⟩, ⟨.polynomial 28, [50, 7, 88], ⟨13, true, (41343/125000)⟩⟩, ⟨.polynomial 59, [50, 19, 89], ⟨123, true, (45521/125000)⟩⟩, ⟨.polynomial 32, [97, 96, 7], ⟨245, true, (5824/15625)⟩⟩, ⟨.polynomial 33, [98, 95, 7], ⟨247, true, (38933/125000)⟩⟩, ⟨.polynomial 34, [97, 40, 5], ⟨125, true, (77809/200000)⟩⟩, ⟨.polynomial 35, [88, 9, 43], ⟨146, true, (13487/40000)⟩⟩, ⟨.polynomial 36, [33, 85], ⟨248, true, (1137/10000)⟩⟩]
def state12 : List Endpoint := [⟨248, true, (1137/10000)⟩, ⟨146, true, (13487/40000)⟩, ⟨125, true, (77809/200000)⟩, ⟨247, true, (38933/125000)⟩, ⟨245, true, (5824/15625)⟩, ⟨123, true, (45521/125000)⟩, ⟨13, true, (41343/125000)⟩, ⟨678, true, (94407/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨248, true, (1137/10000)⟩, ⟨146, true, (13487/40000)⟩, ⟨125, true, (77809/200000)⟩, ⟨247, true, (38933/125000)⟩, ⟨245, true, (5824/15625)⟩, ⟨123, true, (45521/125000)⟩, ⟨13, true, (41343/125000)⟩, ⟨678, true, (94407/1000000)⟩, ⟨157, true, (6081/62500)⟩, ⟨234, true, (33919/250000)⟩, ⟨279, true, (150071/1000000)⟩, ⟨467, true, (15683/125000)⟩, ⟨456, true, (11671/62500)⟩, ⟨568, true, (110467/500000)⟩, ⟨16, true, (8323/62500)⟩, ⟨356, true, (47061/250000)⟩, ⟨168, true, (25329/200000)⟩, ⟨149, true, (98787/1000000)⟩, ⟨358, true, (24453/250000)⟩, ⟨139, true, (23677/200000)⟩, ⟨129, true, (100817/1000000)⟩, ⟨138, true, (3793/31250)⟩, ⟨38, true, (97783/1000000)⟩, ⟨126, true, (148707/1000000)⟩, ⟨569, true, (156461/500000)⟩, ⟨48, true, (161811/500000)⟩, ⟨14, true, (328447/1000000)⟩, ⟨37, true, (18161/62500)⟩, ⟨249, true, (87379/125000)⟩, ⟨124, true, (718561/1000000)⟩, ⟨127, true, (198749/1000000)⟩, ⟨17, true, (142447/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (201399/500000)⟩, ⟨36, true, (1634/15625)⟩, ⟨357, true, (156453/1000000)⟩, ⟨349, false, (12992581853/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (1665587067331/2510000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31977477/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113688911/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 34, 35, 36, 39, 40, 43, 46, 47, 49, 50, 54, 57, 58, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 38, [24, 47], ⟨59, true, (38289/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [54, 16, 76, 37, 26, 65, 60], ⟨468, true, (14253/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [55, 17, 77, 38, 75, 21, 58], ⟨169, true, (2527/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 40, 77, 30, 76, 22, 59], ⟨179, true, (95693/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [51, 59, 76, 78, 82, 19], ⟨357, true, (15709/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [51, 18, 76, 80, 83, 27], ⟨36, true, (52381/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [52, 19, 77, 81, 59, 24], ⟨356, false, (5917/12500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [52, 23, 78, 21, 87, 12, 77], ⟨236, true, (126491/1000000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (126491/1000000)⟩, ⟨356, false, (5917/12500)⟩, ⟨36, true, (52381/500000)⟩, ⟨357, true, (15709/100000)⟩, ⟨179, true, (95693/1000000)⟩, ⟨169, true, (2527/25000)⟩, ⟨468, true, (14253/100000)⟩, ⟨59, true, (38289/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 70, 31, 0, 18, 68, 4], ⟨679, true, (50779/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [41, 70, 75, 1, 88, 15, 40], ⟨16, true, (141079/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [52, 22, 78, 79, 39, 12], ⟨126, true, (74643/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 12, 0, 80, 81, 75, 32], ⟨368, true, (9601/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [53, 69, 42, 15, 21, 77], ⟨347, true, (3507/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [54, 70, 43, 16, 41, 30], ⟨479, true, (54637/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [52, 0, 74, 1, 20, 40, 87], ⟨17, true, (151037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [53, 1, 75, 2, 77, 16, 12], ⟨167, true, (24449/200000)⟩⟩]
def state14 : List Endpoint := [⟨167, true, (24449/200000)⟩, ⟨17, true, (151037/1000000)⟩, ⟨479, true, (54637/500000)⟩, ⟨347, true, (3507/20000)⟩, ⟨368, true, (9601/100000)⟩, ⟨126, true, (74643/500000)⟩, ⟨16, true, (141079/1000000)⟩, ⟨679, true, (50779/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [50, 0, 27, 73, 74, 72, 40], ⟨579, true, (125799/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [50, 8, 3, 28, 46, 6, 37], ⟨127, true, (52301/250000)⟩⟩, ⟨.polynomial 40, [73, 25], ⟨58, true, (694257/1000000)⟩⟩, ⟨.polynomial 41, [85, 3], ⟨124, true, (144419/200000)⟩⟩, ⟨.polynomial 42, [86, 11], ⟨249, true, (21919/31250)⟩⟩, ⟨.polynomial 44, [15, 11, 83], ⟨13, true, (338841/1000000)⟩⟩, ⟨.polynomial 45, [16, 94, 83], ⟨37, true, (145381/500000)⟩⟩, ⟨.polynomial 46, [99, 8, 80], ⟨14, true, (337037/1000000)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (337037/1000000)⟩, ⟨37, true, (145381/500000)⟩, ⟨13, true, (338841/1000000)⟩, ⟨249, true, (21919/31250)⟩, ⟨124, true, (144419/200000)⟩, ⟨58, true, (694257/1000000)⟩, ⟨127, true, (52301/250000)⟩, ⟨579, true, (125799/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 47, [101, 95, 22], ⟨48, true, (32853/100000)⟩⟩, ⟨.polynomial 49, [92, 7, 33], ⟨125, true, (799/2000)⟩⟩, ⟨.polynomial 50, [93, 36, 9], ⟨259, true, (36887/100000)⟩⟩, ⟨.polynomial 51, [84, 38, 11], ⟨146, true, (340709/1000000)⟩⟩, ⟨.polynomial 52, [36, 83, 12], ⟨156, true, (312541/1000000)⟩⟩, ⟨.polynomial 53, [84, 12, 20], ⟨569, true, (320357/1000000)⟩⟩, ⟨.polynomial 54, [108, 103, 8, 29, 81], ⟨15, true, (140731/1000000)⟩⟩, ⟨.polynomial 4, [11, 99, 100, 5, 73], ⟨126, true, (151171/1000000)⟩⟩]
def state16 : List Endpoint := [⟨126, true, (151171/1000000)⟩, ⟨15, true, (140731/1000000)⟩, ⟨569, true, (320357/1000000)⟩, ⟨156, true, (312541/1000000)⟩, ⟨146, true, (340709/1000000)⟩, ⟨259, true, (36887/100000)⟩, ⟨125, true, (799/2000)⟩, ⟨48, true, (32853/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨126, true, (151171/1000000)⟩, ⟨15, true, (140731/1000000)⟩, ⟨569, true, (320357/1000000)⟩, ⟨156, true, (312541/1000000)⟩, ⟨146, true, (340709/1000000)⟩, ⟨259, true, (36887/100000)⟩, ⟨48, true, (32853/100000)⟩, ⟨14, true, (337037/1000000)⟩, ⟨37, true, (145381/500000)⟩, ⟨13, true, (338841/1000000)⟩, ⟨249, true, (21919/31250)⟩, ⟨124, true, (144419/200000)⟩, ⟨58, true, (694257/1000000)⟩, ⟨127, true, (52301/250000)⟩, ⟨167, true, (24449/200000)⟩, ⟨17, true, (151037/1000000)⟩, ⟨368, true, (9601/100000)⟩, ⟨16, true, (141079/1000000)⟩, ⟨679, true, (50779/500000)⟩, ⟨236, true, (126491/1000000)⟩, ⟨356, false, (5917/12500)⟩, ⟨36, true, (52381/500000)⟩, ⟨357, true, (15709/100000)⟩, ⟨179, true, (95693/1000000)⟩, ⟨248, true, (1137/10000)⟩, ⟨247, true, (38933/125000)⟩, ⟨245, true, (5824/15625)⟩, ⟨234, true, (33919/250000)⟩, ⟨149, true, (98787/1000000)⟩, ⟨358, true, (24453/250000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (201399/500000)⟩, ⟨349, false, (12992581853/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (1665587067331/2510000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31977477/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113688911/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 22, 23, 24, 25, 26, 27, 28, 32, 35, 36, 41, 49, 50, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 5, [65, 5, 10, 64, 38], ⟨269, true, (72127/500000)⟩⟩, ⟨.polynomial 6, [77, 30, 75, 67, 41], ⟨38, true, (19559/200000)⟩⟩, ⟨.polynomial 8, [61, 18, 31, 60, 22], ⟨138, true, (122577/1000000)⟩⟩, ⟨.polynomial 10, [78, 31, 72, 14, 49], ⟨129, true, (20277/200000)⟩⟩, ⟨.polynomial 11, [13, 56, 73, 63, 48], ⟨139, true, (23911/200000)⟩⟩, ⟨.polynomial 12, [3, 60, 17, 65, 50], ⟨358, true, (3057/31250)⟩⟩, ⟨.polynomial 13, [16, 58, 2, 60, 41], ⟨149, true, (99151/1000000)⟩⟩, ⟨.polynomial 55, [65, 19, 23, 8, 4, 78, 56], ⟨168, true, (128097/1000000)⟩⟩]
def state17 : List Endpoint := [⟨168, true, (128097/1000000)⟩, ⟨149, true, (99151/1000000)⟩, ⟨358, true, (3057/31250)⟩, ⟨139, true, (23911/200000)⟩, ⟨129, true, (20277/200000)⟩, ⟨138, true, (122577/1000000)⟩, ⟨38, true, (19559/200000)⟩, ⟨269, true, (72127/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 14, [67, 75, 11, 6, 66, 20, 49], ⟨356, true, (189277/1000000)⟩⟩, ⟨.polynomial 15, [32, 36, 65, 20, 4, 34, 45], ⟨137, true, (66957/500000)⟩⟩, ⟨.polynomial 18, [81, 7, 77, 69, 22, 68, 58], ⟨568, true, (110727/500000)⟩⟩, ⟨.polynomial 19, [37, 69, 75, 72, 76, 70, 50], ⟨456, true, (47039/250000)⟩⟩, ⟨.polynomial 20, [77, 2, 74, 73, 37, 70, 51], ⟨467, true, (126583/1000000)⟩⟩, ⟨.polynomial 56, [75, 6, 31, 24, 12, 66, 45], ⟨279, true, (9619/62500)⟩⟩, ⟨.polynomial 57, [74, 14, 38, 72, 80, 18, 47], ⟨234, true, (139819/1000000)⟩⟩, ⟨.polynomial 58, [41, 38, 69, 28, 20, 68, 51], ⟨157, true, (10203/100000)⟩⟩]
def state18 : List Endpoint := [⟨157, true, (10203/100000)⟩, ⟨234, true, (139819/1000000)⟩, ⟨279, true, (9619/62500)⟩, ⟨467, true, (126583/1000000)⟩, ⟨456, true, (47039/250000)⟩, ⟨568, true, (110727/500000)⟩, ⟨137, true, (66957/500000)⟩, ⟨356, true, (189277/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [10, 84, 28, 73, 14, 67, 65], ⟨678, true, (94419/1000000)⟩⟩, ⟨.polynomial 59, [36, 17, 75], ⟨123, true, (185331/500000)⟩⟩, ⟨.polynomial 32, [83, 82, 6], ⟨245, true, (93539/250000)⟩⟩, ⟨.polynomial 33, [84, 81, 6], ⟨247, true, (312583/1000000)⟩⟩, ⟨.polynomial 34, [83, 33, 4], ⟨125, true, (202117/500000)⟩⟩, ⟨.polynomial 35, [74, 8, 35], ⟨146, true, (85457/250000)⟩⟩, ⟨.polynomial 36, [28, 72], ⟨248, true, (4617/40000)⟩⟩, ⟨.polynomial 38, [25, 66], ⟨59, true, (31359/200000)⟩⟩]
def state19 : List Endpoint := [⟨59, true, (31359/200000)⟩, ⟨248, true, (4617/40000)⟩, ⟨146, true, (85457/250000)⟩, ⟨125, true, (202117/500000)⟩, ⟨247, true, (312583/1000000)⟩, ⟨245, true, (93539/250000)⟩, ⟨123, true, (185331/500000)⟩, ⟨678, true, (94419/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 15, 95, 45, 30, 84, 79], ⟨468, true, (71931/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 16, 96, 46, 94, 20, 77], ⟨169, true, (25363/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 48, 96, 34, 95, 21, 78], ⟨179, true, (95817/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [70, 78, 95, 97, 101, 18], ⟨357, true, (78637/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [70, 17, 95, 99, 102, 26], ⟨36, true, (52383/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [71, 18, 96, 100, 78, 23], ⟨356, false, (118339/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [71, 22, 97, 47, 106, 12, 96], ⟨236, true, (127293/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 89, 31, 0, 17, 87, 4], ⟨679, true, (817/8000)⟩⟩]
def state20 : List Endpoint := [⟨679, true, (817/8000)⟩, ⟨236, true, (127293/1000000)⟩, ⟨356, false, (118339/250000)⟩, ⟨36, true, (52383/500000)⟩, ⟨357, true, (78637/500000)⟩, ⟨179, true, (95817/1000000)⟩, ⟨169, true, (25363/250000)⟩, ⟨468, true, (71931/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [62, 89, 94, 1, 107, 41, 47], ⟨16, true, (36069/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [71, 21, 97, 98, 44, 12], ⟨126, true, (151809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 12, 0, 99, 100, 94, 31], ⟨368, true, (48069/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [72, 88, 48, 15, 20, 96], ⟨347, true, (11023/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [73, 89, 49, 16, 46, 29], ⟨479, true, (54891/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [71, 0, 93, 1, 46, 44, 106], ⟨17, true, (153229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [72, 1, 94, 2, 96, 16, 12], ⟨167, true, (122859/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [71, 0, 26, 92, 93, 91, 41], ⟨579, true, (126907/1000000)⟩⟩]
def state21 : List Endpoint := [⟨579, true, (126907/1000000)⟩, ⟨167, true, (122859/1000000)⟩, ⟨17, true, (153229/1000000)⟩, ⟨479, true, (54891/500000)⟩, ⟨347, true, (11023/62500)⟩, ⟨368, true, (48069/500000)⟩, ⟨126, true, (151809/1000000)⟩, ⟨16, true, (36069/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨579, true, (126907/1000000)⟩, ⟨167, true, (122859/1000000)⟩, ⟨17, true, (153229/1000000)⟩, ⟨479, true, (54891/500000)⟩, ⟨368, true, (48069/500000)⟩, ⟨126, true, (151809/1000000)⟩, ⟨16, true, (36069/250000)⟩, ⟨679, true, (817/8000)⟩, ⟨236, true, (127293/1000000)⟩, ⟨356, false, (118339/250000)⟩, ⟨36, true, (52383/500000)⟩, ⟨357, true, (78637/500000)⟩, ⟨179, true, (95817/1000000)⟩, ⟨468, true, (71931/500000)⟩, ⟨59, true, (31359/200000)⟩, ⟨248, true, (4617/40000)⟩, ⟨247, true, (312583/1000000)⟩, ⟨245, true, (93539/250000)⟩, ⟨678, true, (94419/1000000)⟩, ⟨157, true, (10203/100000)⟩, ⟨234, true, (139819/1000000)⟩, ⟨279, true, (9619/62500)⟩, ⟨467, true, (126583/1000000)⟩, ⟨149, true, (99151/1000000)⟩, ⟨358, true, (3057/31250)⟩, ⟨129, true, (20277/200000)⟩, ⟨124, true, (144419/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (201399/500000)⟩, ⟨349, false, (12992581853/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (1665587067331/2510000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31977477/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113688911/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 23, 24, 25, 26, 27, 33, 34, 36, 51, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [28, 7, 3, 22, 26, 5, 25], ⟨127, true, (211193/1000000)⟩⟩, ⟨.polynomial 40, [49, 19], ⟨58, true, (694269/1000000)⟩⟩, ⟨.polynomial 41, [61, 3], ⟨124, true, (722709/1000000)⟩⟩, ⟨.polynomial 42, [62, 10], ⟨249, true, (28079/40000)⟩⟩, ⟨.polynomial 44, [14, 10, 59], ⟨13, true, (171021/500000)⟩⟩, ⟨.polynomial 45, [15, 70, 59], ⟨37, true, (145383/500000)⟩⟩, ⟨.polynomial 46, [75, 8, 56], ⟨14, true, (339229/1000000)⟩⟩, ⟨.polynomial 47, [77, 71, 20], ⟨48, true, (164931/500000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (164931/500000)⟩, ⟨14, true, (339229/1000000)⟩, ⟨37, true, (145383/500000)⟩, ⟨13, true, (171021/500000)⟩, ⟨249, true, (28079/40000)⟩, ⟨124, true, (722709/1000000)⟩, ⟨58, true, (694269/1000000)⟩, ⟨127, true, (211193/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 49, [68, 7, 27], ⟨125, true, (406223/1000000)⟩⟩, ⟨.polynomial 50, [69, 30, 9], ⟨259, true, (373811/1000000)⟩⟩, ⟨.polynomial 51, [60, 32, 11], ⟨146, true, (171221/500000)⟩⟩, ⟨.polynomial 52, [30, 59, 12], ⟨156, true, (317889/1000000)⟩⟩, ⟨.polynomial 53, [60, 12, 19], ⟨569, true, (20127/62500)⟩⟩, ⟨.polynomial 54, [84, 79, 8, 27, 57], ⟨15, true, (35707/250000)⟩⟩, ⟨.polynomial 4, [11, 75, 76, 5, 49], ⟨126, true, (951/6250)⟩⟩, ⟨.polynomial 5, [77, 5, 11, 76, 50], ⟨269, true, (144997/1000000)⟩⟩]
def state23 : List Endpoint := [⟨269, true, (144997/1000000)⟩, ⟨126, true, (951/6250)⟩, ⟨15, true, (35707/250000)⟩, ⟨569, true, (20127/62500)⟩, ⟨156, true, (317889/1000000)⟩, ⟨146, true, (171221/500000)⟩, ⟨259, true, (373811/1000000)⟩, ⟨125, true, (406223/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 6, [89, 40, 87, 79, 53], ⟨38, true, (24449/250000)⟩⟩, ⟨.polynomial 8, [73, 21, 41, 72, 26], ⟨138, true, (61359/500000)⟩⟩, ⟨.polynomial 10, [90, 41, 84, 15, 61], ⟨129, true, (50753/500000)⟩⟩, ⟨.polynomial 11, [14, 68, 85, 75, 60], ⟨139, true, (60003/500000)⟩⟩, ⟨.polynomial 12, [3, 72, 18, 77, 62], ⟨358, true, (48913/500000)⟩⟩, ⟨.polynomial 13, [17, 70, 2, 72, 53], ⟨149, true, (24809/250000)⟩⟩, ⟨.polynomial 55, [77, 20, 26, 8, 4, 90, 68], ⟨168, true, (128393/1000000)⟩⟩, ⟨.polynomial 14, [79, 87, 11, 6, 78, 21, 61], ⟨356, true, (94987/500000)⟩⟩]
def state24 : List Endpoint := [⟨356, true, (94987/500000)⟩, ⟨168, true, (128393/1000000)⟩, ⟨149, true, (24809/250000)⟩, ⟨358, true, (48913/500000)⟩, ⟨139, true, (60003/500000)⟩, ⟨129, true, (50753/500000)⟩, ⟨138, true, (61359/500000)⟩, ⟨38, true, (24449/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 15, [36, 44, 77, 21, 4, 40, 57], ⟨137, true, (26953/200000)⟩⟩, ⟨.polynomial 18, [93, 7, 89, 81, 23, 80, 70], ⟨568, true, (55379/250000)⟩⟩, ⟨.polynomial 19, [43, 81, 87, 84, 88, 82, 62], ⟨456, true, (47089/250000)⟩⟩, ⟨.polynomial 20, [89, 2, 86, 85, 43, 82, 63], ⟨467, true, (126861/1000000)⟩⟩, ⟨.polynomial 56, [87, 6, 35, 25, 12, 78, 57], ⟨279, true, (30957/200000)⟩⟩, ⟨.polynomial 57, [86, 14, 44, 84, 92, 18, 59], ⟨234, true, (70423/500000)⟩⟩, ⟨.polynomial 58, [47, 42, 81, 29, 20, 80, 63], ⟨157, true, (102973/1000000)⟩⟩, ⟨.polynomial 23, [10, 96, 29, 85, 14, 79, 77], ⟨678, true, (94421/1000000)⟩⟩]
def state25 : List Endpoint := [⟨678, true, (94421/1000000)⟩, ⟨157, true, (102973/1000000)⟩, ⟨234, true, (70423/500000)⟩, ⟨279, true, (30957/200000)⟩, ⟨467, true, (126861/1000000)⟩, ⟨456, true, (47089/250000)⟩, ⟨568, true, (55379/250000)⟩, ⟨137, true, (26953/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨678, true, (94421/1000000)⟩, ⟨157, true, (102973/1000000)⟩, ⟨234, true, (70423/500000)⟩, ⟨279, true, (30957/200000)⟩, ⟨467, true, (126861/1000000)⟩, ⟨456, true, (47089/250000)⟩, ⟨568, true, (55379/250000)⟩, ⟨356, true, (94987/500000)⟩, ⟨168, true, (128393/1000000)⟩, ⟨149, true, (24809/250000)⟩, ⟨358, true, (48913/500000)⟩, ⟨139, true, (60003/500000)⟩, ⟨129, true, (50753/500000)⟩, ⟨138, true, (61359/500000)⟩, ⟨38, true, (24449/250000)⟩, ⟨126, true, (951/6250)⟩, ⟨569, true, (20127/62500)⟩, ⟨48, true, (164931/500000)⟩, ⟨14, true, (339229/1000000)⟩, ⟨37, true, (145383/500000)⟩, ⟨13, true, (171021/500000)⟩, ⟨249, true, (28079/40000)⟩, ⟨124, true, (722709/1000000)⟩, ⟨127, true, (211193/1000000)⟩, ⟨167, true, (122859/1000000)⟩, ⟨17, true, (153229/1000000)⟩, ⟨16, true, (36069/250000)⟩, ⟨236, true, (127293/1000000)⟩, ⟨36, true, (52383/500000)⟩, ⟨357, true, (78637/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (201399/500000)⟩, ⟨349, false, (12992581853/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (1665587067331/2510000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31977477/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113688911/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 24, 25, 26, 27, 28, 29, 31, 33, 34, 38, 40, 42, 43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 59, [27, 15, 55], ⟨123, true, (372453/1000000)⟩⟩, ⟨.polynomial 32, [63, 62, 6], ⟨245, true, (93589/250000)⟩⟩, ⟨.polynomial 33, [64, 61, 6], ⟨247, true, (312861/1000000)⟩⟩, ⟨.polynomial 34, [63, 26, 4], ⟨125, true, (203583/500000)⟩⟩, ⟨.polynomial 35, [54, 8, 28], ⟨146, true, (1071/3125)⟩⟩, ⟨.polynomial 36, [22, 52], ⟨248, true, (115893/1000000)⟩⟩, ⟨.polynomial 38, [22, 48], ⟨59, true, (31523/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [53, 14, 75, 35, 24, 64, 59], ⟨468, true, (72169/500000)⟩⟩]
def state26 : List Endpoint := [⟨468, true, (72169/500000)⟩, ⟨59, true, (31523/200000)⟩, ⟨248, true, (115893/1000000)⟩, ⟨146, true, (1071/3125)⟩, ⟨125, true, (203583/500000)⟩, ⟨247, true, (312861/1000000)⟩, ⟨245, true, (93589/250000)⟩, ⟨123, true, (372453/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 15, 76, 36, 74, 19, 57], ⟨169, true, (25399/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 38, 76, 28, 75, 20, 58], ⟨179, true, (19173/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [52, 58, 75, 77, 81, 17], ⟨357, true, (78699/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [52, 17, 75, 79, 57, 21], ⟨356, false, (94671/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [52, 20, 76, 38, 85, 11, 75], ⟨236, true, (63757/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 68, 28, 0, 16, 66, 3], ⟨679, true, (102259/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [44, 68, 73, 1, 86, 34, 39], ⟨16, true, (36319/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [53, 20, 76, 77, 37, 11], ⟨126, true, (152287/1000000)⟩⟩]
def state27 : List Endpoint := [⟨126, true, (152287/1000000)⟩, ⟨16, true, (36319/250000)⟩, ⟨679, true, (102259/1000000)⟩, ⟨236, true, (63757/500000)⟩, ⟨356, false, (94671/200000)⟩, ⟨357, true, (78699/500000)⟩, ⟨179, true, (19173/200000)⟩, ⟨169, true, (25399/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 11, 0, 78, 79, 73, 29], ⟨368, true, (96153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [54, 67, 40, 14, 19, 75], ⟨347, true, (8831/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [55, 68, 41, 15, 39, 27], ⟨479, true, (6869/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [53, 0, 72, 1, 39, 37, 85], ⟨17, true, (153939/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 1, 73, 2, 75, 15, 11], ⟨167, true, (122993/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [53, 0, 25, 71, 72, 70, 37], ⟨579, true, (127157/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [53, 8, 3, 26, 44, 6, 34], ⟨127, true, (529/2500)⟩⟩, ⟨.polynomial 40, [71, 23], ⟨58, true, (694271/1000000)⟩⟩]
def state28 : List Endpoint := [⟨58, true, (694271/1000000)⟩, ⟨127, true, (529/2500)⟩, ⟨579, true, (127157/1000000)⟩, ⟨167, true, (122993/1000000)⟩, ⟨17, true, (153939/1000000)⟩, ⟨479, true, (6869/62500)⟩, ⟨347, true, (8831/50000)⟩, ⟨368, true, (96153/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [83, 3], ⟨124, true, (722843/1000000)⟩⟩, ⟨.polynomial 42, [84, 11], ⟨249, true, (702109/1000000)⟩⟩, ⟨.polynomial 44, [54, 11, 81], ⟨13, true, (171521/500000)⟩⟩, ⟨.polynomial 46, [96, 7, 77], ⟨14, true, (339939/1000000)⟩⟩, ⟨.polynomial 47, [98, 92, 20], ⟨48, true, (165169/500000)⟩⟩, ⟨.polynomial 49, [89, 6, 30], ⟨125, true, (407573/1000000)⟩⟩, ⟨.polynomial 50, [90, 33, 8], ⟨259, true, (187471/500000)⟩⟩, ⟨.polynomial 51, [81, 35, 10], ⟨146, true, (171427/500000)⟩⟩]
def state29 : List Endpoint := [⟨146, true, (171427/500000)⟩, ⟨259, true, (187471/500000)⟩, ⟨125, true, (407573/1000000)⟩, ⟨48, true, (165169/500000)⟩, ⟨14, true, (339939/1000000)⟩, ⟨13, true, (171521/500000)⟩, ⟨249, true, (702109/1000000)⟩, ⟨124, true, (722843/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨146, true, (171427/500000)⟩, ⟨259, true, (187471/500000)⟩, ⟨125, true, (407573/1000000)⟩, ⟨48, true, (165169/500000)⟩, ⟨14, true, (339939/1000000)⟩, ⟨13, true, (171521/500000)⟩, ⟨249, true, (702109/1000000)⟩, ⟨124, true, (722843/1000000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨127, true, (529/2500)⟩, ⟨579, true, (127157/1000000)⟩, ⟨167, true, (122993/1000000)⟩, ⟨17, true, (153939/1000000)⟩, ⟨368, true, (96153/1000000)⟩, ⟨16, true, (36319/250000)⟩, ⟨679, true, (102259/1000000)⟩, ⟨236, true, (63757/500000)⟩, ⟨356, false, (94671/200000)⟩, ⟨357, true, (78699/500000)⟩, ⟨179, true, (19173/200000)⟩, ⟨59, true, (31523/200000)⟩, ⟨248, true, (115893/1000000)⟩, ⟨247, true, (312861/1000000)⟩, ⟨245, true, (93589/250000)⟩, ⟨157, true, (102973/1000000)⟩, ⟨234, true, (70423/500000)⟩, ⟨149, true, (24809/250000)⟩, ⟨358, true, (48913/500000)⟩, ⟨38, true, (24449/250000)⟩, ⟨37, true, (145383/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (201399/500000)⟩, ⟨349, false, (12992581853/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (1665587067331/2510000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31977477/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113688911/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 20, 21, 22, 25, 26, 29, 30, 33, 34, 41, 42, 46, 51, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 52, [24, 48, 11], ⟨156, true, (159483/500000)⟩⟩, ⟨.polynomial 53, [49, 11, 16], ⟨569, true, (20151/62500)⟩⟩, ⟨.polynomial 54, [73, 68, 7, 22, 47], ⟨15, true, (143357/1000000)⟩⟩, ⟨.polynomial 4, [10, 64, 65, 5, 42], ⟨126, true, (3809/25000)⟩⟩, ⟨.polynomial 5, [66, 5, 10, 65, 43], ⟨269, true, (145167/1000000)⟩⟩, ⟨.polynomial 8, [61, 18, 32, 60, 22], ⟨138, true, (24547/200000)⟩⟩, ⟨.polynomial 10, [78, 32, 72, 13, 50], ⟨129, true, (101533/1000000)⟩⟩, ⟨.polynomial 11, [12, 56, 73, 63, 50], ⟨139, true, (120147/1000000)⟩⟩]
def state30 : List Endpoint := [⟨139, true, (120147/1000000)⟩, ⟨129, true, (101533/1000000)⟩, ⟨138, true, (24547/200000)⟩, ⟨269, true, (145167/1000000)⟩, ⟨126, true, (3809/25000)⟩, ⟨15, true, (143357/1000000)⟩, ⟨569, true, (20151/62500)⟩, ⟨156, true, (159483/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 13, [14, 57, 1, 59, 44], ⟨149, true, (12407/125000)⟩⟩, ⟨.polynomial 55, [64, 17, 22, 6, 3, 77, 55], ⟨168, true, (6423/50000)⟩⟩, ⟨.polynomial 14, [66, 74, 9, 38, 65, 18, 51], ⟨356, true, (95057/500000)⟩⟩, ⟨.polynomial 15, [30, 36, 64, 18, 3, 33, 48], ⟨137, true, (134987/1000000)⟩⟩, ⟨.polynomial 19, [35, 67, 73, 70, 74, 68, 52], ⟨456, true, (5887/31250)⟩⟩, ⟨.polynomial 20, [75, 1, 72, 71, 35, 68, 53], ⟨467, true, (126931/1000000)⟩⟩, ⟨.polynomial 56, [73, 5, 29, 21, 9, 64, 47], ⟨279, true, (15499/100000)⟩⟩, ⟨.polynomial 57, [72, 11, 36, 70, 78, 15, 49], ⟨234, true, (28219/200000)⟩⟩]
def state31 : List Endpoint := [⟨234, true, (28219/200000)⟩, ⟨279, true, (15499/100000)⟩, ⟨467, true, (126931/1000000)⟩, ⟨456, true, (5887/31250)⟩, ⟨137, true, (134987/1000000)⟩, ⟨356, true, (95057/500000)⟩, ⟨168, true, (6423/50000)⟩, ⟨149, true, (12407/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 58, [39, 35, 67, 25, 17, 66, 53], ⟨157, true, (103179/1000000)⟩⟩, ⟨.polynomial 59, [33, 13, 72], ⟨123, true, (186437/500000)⟩⟩, ⟨.polynomial 32, [80, 79, 5], ⟨245, true, (23399/62500)⟩⟩, ⟨.polynomial 33, [81, 78, 5], ⟨247, true, (312931/1000000)⟩⟩, ⟨.polynomial 34, [80, 29, 3], ⟨125, true, (407779/1000000)⟩⟩, ⟨.polynomial 35, [71, 7, 32], ⟨146, true, (85731/250000)⟩⟩, ⟨.polynomial 36, [25, 69], ⟨248, true, (5803/50000)⟩⟩, ⟨.polynomial 38, [21, 65], ⟨59, true, (157803/1000000)⟩⟩]
def state32 : List Endpoint := [⟨59, true, (157803/1000000)⟩, ⟨248, true, (5803/50000)⟩, ⟨146, true, (85731/250000)⟩, ⟨125, true, (407779/1000000)⟩, ⟨247, true, (312931/1000000)⟩, ⟨245, true, (23399/62500)⟩, ⟨123, true, (186437/500000)⟩, ⟨157, true, (103179/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [70, 13, 92, 54, 27, 81, 76], ⟨468, true, (144479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 14, 93, 55, 91, 17, 74], ⟨169, true, (101641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 44, 93, 55, 92, 18, 75], ⟨179, true, (2397/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [69, 75, 92, 94, 98, 16], ⟨357, true, (157423/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [69, 18, 92, 42, 101, 10, 91], ⟨236, true, (63783/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 84, 25, 0, 14, 82, 2], ⟨679, true, (102291/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [61, 84, 89, 1, 102, 35, 42], ⟨16, true, (18199/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [70, 18, 92, 93, 38, 10], ⟨126, true, (38097/250000)⟩⟩]
def state33 : List Endpoint := [⟨126, true, (38097/250000)⟩, ⟨16, true, (18199/125000)⟩, ⟨679, true, (102291/1000000)⟩, ⟨236, true, (63783/500000)⟩, ⟨357, true, (157423/1000000)⟩, ⟨179, true, (2397/25000)⟩, ⟨169, true, (101641/1000000)⟩, ⟨468, true, (144479/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 10, 0, 94, 95, 89, 26], ⟨368, true, (19231/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [71, 83, 42, 13, 17, 91], ⟨347, true, (176683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [72, 84, 43, 14, 40, 25], ⟨479, true, (109933/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [70, 0, 88, 1, 40, 39, 101], ⟨17, true, (154161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 1, 89, 2, 91, 14, 10], ⟨167, true, (61513/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [70, 0, 23, 87, 88, 86, 35], ⟨579, true, (25443/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [70, 8, 3, 24, 45, 6, 31], ⟨127, true, (211691/1000000)⟩⟩, ⟨.polynomial 41, [98, 2], ⟨124, true, (180719/250000)⟩⟩]
def state34 : List Endpoint := [⟨124, true, (180719/250000)⟩, ⟨127, true, (211691/1000000)⟩, ⟨579, true, (25443/200000)⟩, ⟨167, true, (61513/500000)⟩, ⟨17, true, (154161/1000000)⟩, ⟨479, true, (109933/1000000)⟩, ⟨347, true, (176683/1000000)⟩, ⟨368, true, (19231/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨124, true, (180719/250000)⟩, ⟨127, true, (211691/1000000)⟩, ⟨579, true, (25443/200000)⟩, ⟨167, true, (61513/500000)⟩, ⟨17, true, (154161/1000000)⟩, ⟨368, true, (19231/200000)⟩, ⟨16, true, (18199/125000)⟩, ⟨679, true, (102291/1000000)⟩, ⟨236, true, (63783/500000)⟩, ⟨357, true, (157423/1000000)⟩, ⟨179, true, (2397/25000)⟩, ⟨468, true, (144479/1000000)⟩, ⟨59, true, (157803/1000000)⟩, ⟨248, true, (5803/50000)⟩, ⟨247, true, (312931/1000000)⟩, ⟨245, true, (23399/62500)⟩, ⟨157, true, (103179/1000000)⟩, ⟨234, true, (28219/200000)⟩, ⟨279, true, (15499/100000)⟩, ⟨467, true, (126931/1000000)⟩, ⟨149, true, (12407/125000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨356, false, (94671/200000)⟩, ⟨358, true, (48913/500000)⟩, ⟨38, true, (24449/250000)⟩, ⟨37, true, (145383/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (201399/500000)⟩, ⟨349, false, (12992581853/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (1665587067331/2510000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31977477/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113688911/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 7, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 23, 24, 25, 26, 31, 48, 57, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 42, [55, 7], ⟨249, true, (702141/1000000)⟩⟩, ⟨.polynomial 44, [27, 7, 52], ⟨13, true, (171679/500000)⟩⟩, ⟨.polynomial 46, [67, 6, 48], ⟨14, true, (340161/1000000)⟩⟩, ⟨.polynomial 47, [69, 63, 14], ⟨48, true, (330479/1000000)⟩⟩, ⟨.polynomial 49, [60, 5, 20], ⟨125, true, (40787/100000)⟩⟩, ⟨.polynomial 50, [61, 23, 7], ⟨259, true, (75041/200000)⟩⟩, ⟨.polynomial 51, [52, 25, 9], ⟨146, true, (342957/1000000)⟩⟩, ⟨.polynomial 52, [23, 51, 10], ⟨156, true, (63841/200000)⟩⟩]
def state35 : List Endpoint := [⟨156, true, (63841/200000)⟩, ⟨146, true, (342957/1000000)⟩, ⟨259, true, (75041/200000)⟩, ⟨125, true, (40787/100000)⟩, ⟨48, true, (330479/1000000)⟩, ⟨14, true, (340161/1000000)⟩, ⟨13, true, (171679/500000)⟩, ⟨249, true, (702141/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 53, [52, 10, 15], ⟨569, true, (161253/500000)⟩⟩, ⟨.polynomial 54, [76, 71, 7, 21, 50], ⟨15, true, (28699/200000)⟩⟩, ⟨.polynomial 4, [10, 67, 68, 5, 45], ⟨126, true, (38101/250000)⟩⟩, ⟨.polynomial 5, [69, 5, 10, 68, 46], ⟨269, true, (145207/1000000)⟩⟩, ⟨.polynomial 8, [64, 17, 35, 63, 34], ⟨138, true, (122737/1000000)⟩⟩, ⟨.polynomial 10, [81, 33, 75, 13, 53], ⟨129, true, (101539/1000000)⟩⟩, ⟨.polynomial 11, [12, 59, 76, 66, 53], ⟨139, true, (120191/1000000)⟩⟩, ⟨.polynomial 13, [14, 60, 1, 62, 47], ⟨149, true, (4963/50000)⟩⟩]
def state36 : List Endpoint := [⟨149, true, (4963/50000)⟩, ⟨139, true, (120191/1000000)⟩, ⟨129, true, (101539/1000000)⟩, ⟨138, true, (122737/1000000)⟩, ⟨269, true, (145207/1000000)⟩, ⟨126, true, (38101/250000)⟩, ⟨15, true, (28699/200000)⟩, ⟨569, true, (161253/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 55, [67, 37, 21, 6, 3, 80, 58], ⟨168, true, (32119/250000)⟩⟩, ⟨.polynomial 14, [69, 77, 9, 41, 68, 38, 54], ⟨356, true, (38029/200000)⟩⟩, ⟨.polynomial 15, [28, 35, 67, 18, 3, 32, 51], ⟨137, true, (67523/500000)⟩⟩, ⟨.polynomial 19, [34, 70, 76, 73, 77, 71, 55], ⟨456, true, (47097/250000)⟩⟩, ⟨.polynomial 20, [78, 1, 75, 74, 34, 71, 56], ⟨467, true, (126949/1000000)⟩⟩, ⟨.polynomial 56, [76, 5, 28, 21, 9, 67, 50], ⟨279, true, (155039/1000000)⟩⟩, ⟨.polynomial 57, [75, 11, 35, 73, 81, 15, 52], ⟨234, true, (141167/1000000)⟩⟩, ⟨.polynomial 58, [38, 33, 70, 24, 17, 69, 56], ⟨157, true, (51613/500000)⟩⟩]
def state37 : List Endpoint := [⟨157, true, (51613/500000)⟩, ⟨234, true, (141167/1000000)⟩, ⟨279, true, (155039/1000000)⟩, ⟨467, true, (126949/1000000)⟩, ⟨456, true, (47097/250000)⟩, ⟨137, true, (67523/500000)⟩, ⟨356, true, (38029/200000)⟩, ⟨168, true, (32119/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 59, [32, 13, 75], ⟨123, true, (37297/100000)⟩⟩, ⟨.polynomial 32, [83, 82, 5], ⟨245, true, (93597/250000)⟩⟩, ⟨.polynomial 33, [84, 81, 5], ⟨247, true, (312949/1000000)⟩⟩, ⟨.polynomial 34, [83, 28, 3], ⟨125, true, (407917/1000000)⟩⟩, ⟨.polynomial 35, [74, 7, 31], ⟨146, true, (13719/40000)⟩⟩, ⟨.polynomial 36, [25, 72], ⟨248, true, (11611/100000)⟩⟩, ⟨.polynomial 38, [21, 68], ⟨59, true, (157847/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 13, 95, 57, 27, 84, 79], ⟨468, true, (72259/500000)⟩⟩]
def state38 : List Endpoint := [⟨468, true, (72259/500000)⟩, ⟨59, true, (157847/1000000)⟩, ⟨248, true, (11611/100000)⟩, ⟨146, true, (13719/40000)⟩, ⟨125, true, (407917/1000000)⟩, ⟨247, true, (312949/1000000)⟩, ⟨245, true, (93597/250000)⟩, ⟨123, true, (37297/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 14, 96, 58, 94, 17, 77], ⟨169, true, (20331/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 42, 96, 58, 95, 18, 78], ⟨179, true, (19177/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [72, 78, 95, 97, 101, 16], ⟨357, true, (39357/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [72, 18, 95, 41, 104, 10, 94], ⟨236, true, (63789/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 87, 25, 0, 14, 85, 2], ⟨679, true, (102299/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [64, 87, 92, 1, 105, 35, 41], ⟨16, true, (145691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [73, 18, 95, 96, 38, 10], ⟨126, true, (152411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [73, 85, 40, 12, 16, 93], ⟨347, true, (1767/10000)⟩⟩]
def state39 : List Endpoint := [⟨347, true, (1767/10000)⟩, ⟨126, true, (152411/1000000)⟩, ⟨16, true, (145691/1000000)⟩, ⟨679, true, (102299/1000000)⟩, ⟨236, true, (63789/500000)⟩, ⟨357, true, (39357/250000)⟩, ⟨179, true, (19177/200000)⟩, ⟨169, true, (20331/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨347, true, (1767/10000)⟩, ⟨126, true, (152411/1000000)⟩, ⟨16, true, (145691/1000000)⟩, ⟨679, true, (102299/1000000)⟩, ⟨236, true, (63789/500000)⟩, ⟨357, true, (39357/250000)⟩, ⟨179, true, (19177/200000)⟩, ⟨169, true, (20331/200000)⟩, ⟨468, true, (72259/500000)⟩, ⟨59, true, (157847/1000000)⟩, ⟨248, true, (11611/100000)⟩, ⟨146, true, (13719/40000)⟩, ⟨247, true, (312949/1000000)⟩, ⟨245, true, (93597/250000)⟩, ⟨157, true, (51613/500000)⟩, ⟨234, true, (141167/1000000)⟩, ⟨279, true, (155039/1000000)⟩, ⟨467, true, (126949/1000000)⟩, ⟨149, true, (4963/50000)⟩, ⟨129, true, (101539/1000000)⟩, ⟨138, true, (122737/1000000)⟩, ⟨569, true, (161253/500000)⟩, ⟨14, true, (340161/1000000)⟩, ⟨13, true, (171679/500000)⟩, ⟨249, true, (702141/1000000)⟩, ⟨124, true, (180719/250000)⟩, ⟨127, true, (211691/1000000)⟩, ⟨368, true, (19231/200000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨38, true, (24449/250000)⟩, ⟨37, true, (145383/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (201399/500000)⟩, ⟨349, false, (12992581853/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (1665587067331/2510000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31977477/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113688911/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 24, 26, 27, 31, 37, 38, 39, 40, 41, 45, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [39, 51, 26, 12, 24, 18], ⟨479, true, (5497/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [37, 0, 55, 1, 24, 23, 67], ⟨17, true, (154231/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 1, 56, 2, 58, 13, 9], ⟨167, true, (24607/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [37, 0, 20, 54, 55, 53, 24], ⟨579, true, (31807/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [37, 7, 3, 21, 29, 5, 23], ⟨127, true, (211713/1000000)⟩⟩, ⟨.polynomial 41, [65, 2], ⟨124, true, (144577/200000)⟩⟩, ⟨.polynomial 42, [66, 9], ⟨249, true, (702149/1000000)⟩⟩, ⟨.polynomial 44, [38, 9, 63], ⟨13, true, (343457/1000000)⟩⟩]
def state40 : List Endpoint := [⟨13, true, (343457/1000000)⟩, ⟨249, true, (702149/1000000)⟩, ⟨124, true, (144577/200000)⟩, ⟨127, true, (211713/1000000)⟩, ⟨579, true, (31807/250000)⟩, ⟨167, true, (24607/200000)⟩, ⟨17, true, (154231/1000000)⟩, ⟨479, true, (5497/50000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 46, [77, 6, 59], ⟨14, true, (340231/1000000)⟩⟩, ⟨.polynomial 47, [79, 74, 17], ⟨48, true, (165259/500000)⟩⟩, ⟨.polynomial 49, [71, 5, 24], ⟨125, true, (407939/1000000)⟩⟩, ⟨.polynomial 50, [72, 27, 7], ⟨259, true, (375267/1000000)⟩⟩, ⟨.polynomial 51, [63, 29, 9], ⟨146, true, (42873/125000)⟩⟩, ⟨.polynomial 52, [27, 62, 10], ⟨156, true, (319261/1000000)⟩⟩, ⟨.polynomial 53, [63, 10, 17], ⟨569, true, (322527/1000000)⟩⟩, ⟨.polynomial 54, [86, 81, 7, 24, 61], ⟨15, true, (143533/1000000)⟩⟩]
def state41 : List Endpoint := [⟨15, true, (143533/1000000)⟩, ⟨569, true, (322527/1000000)⟩, ⟨156, true, (319261/1000000)⟩, ⟨146, true, (42873/125000)⟩, ⟨259, true, (375267/1000000)⟩, ⟨125, true, (407939/1000000)⟩, ⟨48, true, (165259/500000)⟩, ⟨14, true, (340231/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 4, [10, 78, 79, 5, 56], ⟨126, true, (30483/200000)⟩⟩, ⟨.polynomial 5, [80, 5, 10, 79, 57], ⟨269, true, (2269/15625)⟩⟩, ⟨.polynomial 10, [90, 36, 84, 12, 63], ⟨129, true, (101541/1000000)⟩⟩, ⟨.polynomial 11, [11, 69, 85, 76, 63], ⟨139, true, (24041/200000)⟩⟩, ⟨.polynomial 13, [13, 70, 1, 72, 57], ⟨149, true, (49631/500000)⟩⟩, ⟨.polynomial 55, [77, 49, 48, 5, 41, 89, 68], ⟨168, true, (803/6250)⟩⟩, ⟨.polynomial 14, [79, 87, 8, 51, 78, 50, 64], ⟨356, true, (23769/125000)⟩⟩, ⟨.polynomial 15, [29, 38, 77, 17, 3, 35, 61], ⟨137, true, (135063/1000000)⟩⟩]
def state42 : List Endpoint := [⟨137, true, (135063/1000000)⟩, ⟨356, true, (23769/125000)⟩, ⟨168, true, (803/6250)⟩, ⟨149, true, (49631/500000)⟩, ⟨139, true, (24041/200000)⟩, ⟨129, true, (101541/1000000)⟩, ⟨269, true, (2269/15625)⟩, ⟨126, true, (30483/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 19, [37, 80, 86, 83, 87, 81, 65], ⟨456, true, (188389/1000000)⟩⟩, ⟨.polynomial 20, [88, 1, 85, 84, 37, 81, 66], ⟨467, true, (63477/500000)⟩⟩, ⟨.polynomial 56, [86, 5, 29, 20, 8, 77, 60], ⟨279, true, (38763/250000)⟩⟩, ⟨.polynomial 57, [85, 10, 37, 83, 91, 14, 62], ⟨234, true, (35297/250000)⟩⟩, ⟨.polynomial 58, [41, 34, 80, 23, 16, 79, 66], ⟨157, true, (103237/1000000)⟩⟩, ⟨.polynomial 59, [33, 12, 85], ⟨123, true, (372993/1000000)⟩⟩, ⟨.polynomial 32, [93, 92, 5], ⟨245, true, (374389/1000000)⟩⟩, ⟨.polynomial 33, [94, 91, 5], ⟨247, true, (156477/500000)⟩⟩]
def state43 : List Endpoint := [⟨247, true, (156477/500000)⟩, ⟨245, true, (374389/1000000)⟩, ⟨123, true, (372993/1000000)⟩, ⟨157, true, (103237/1000000)⟩, ⟨234, true, (35297/250000)⟩, ⟨279, true, (38763/250000)⟩, ⟨467, true, (63477/500000)⟩, ⟨456, true, (188389/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨247, true, (156477/500000)⟩, ⟨245, true, (374389/1000000)⟩, ⟨123, true, (372993/1000000)⟩, ⟨157, true, (103237/1000000)⟩, ⟨234, true, (35297/250000)⟩, ⟨279, true, (38763/250000)⟩, ⟨467, true, (63477/500000)⟩, ⟨456, true, (188389/1000000)⟩, ⟨356, true, (23769/125000)⟩, ⟨168, true, (803/6250)⟩, ⟨149, true, (49631/500000)⟩, ⟨139, true, (24041/200000)⟩, ⟨129, true, (101541/1000000)⟩, ⟨126, true, (30483/200000)⟩, ⟨569, true, (322527/1000000)⟩, ⟨48, true, (165259/500000)⟩, ⟨14, true, (340231/1000000)⟩, ⟨13, true, (343457/1000000)⟩, ⟨249, true, (702149/1000000)⟩, ⟨124, true, (144577/200000)⟩, ⟨127, true, (211713/1000000)⟩, ⟨167, true, (24607/200000)⟩, ⟨17, true, (154231/1000000)⟩, ⟨16, true, (145691/1000000)⟩, ⟨357, true, (39357/250000)⟩, ⟨138, true, (122737/1000000)⟩, ⟨368, true, (19231/200000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨38, true, (24449/250000)⟩, ⟨37, true, (145383/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (201399/500000)⟩, ⟨349, false, (12992581853/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (1665587067331/2510000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31977477/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113688911/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 17, 22, 23, 24, 25, 26, 27, 29, 30, 34, 37, 52, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 34, [59, 20, 3], ⟨125, true, (8159/20000)⟩⟩, ⟨.polynomial 35, [50, 7, 22], ⟨146, true, (342989/1000000)⟩⟩, ⟨.polynomial 36, [17, 48], ⟨248, true, (116123/1000000)⟩⟩, ⟨.polynomial 38, [17, 44], ⟨59, true, (157857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [49, 12, 70, 34, 19, 60, 55], ⟨468, true, (9033/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 13, 71, 35, 69, 16, 53], ⟨169, true, (101659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [51, 30, 71, 35, 70, 17, 54], ⟨179, true, (47943/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [47, 16, 70, 30, 78, 9, 69], ⟨236, true, (127581/1000000)⟩⟩]
def state44 : List Endpoint := [⟨236, true, (127581/1000000)⟩, ⟨179, true, (47943/500000)⟩, ⟨169, true, (101659/1000000)⟩, ⟨468, true, (9033/62500)⟩, ⟨59, true, (157857/1000000)⟩, ⟨248, true, (116123/1000000)⟩, ⟨146, true, (342989/1000000)⟩, ⟨125, true, (8159/20000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 62, 21, 0, 13, 60, 1], ⟨679, true, (102301/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [40, 62, 67, 1, 79, 26, 31], ⟨16, true, (72861/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [48, 17, 70, 71, 29, 9], ⟨126, true, (4763/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [48, 60, 31, 11, 15, 68], ⟨347, true, (35341/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [49, 61, 32, 12, 30, 22], ⟨479, true, (54971/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [48, 0, 65, 1, 30, 29, 77], ⟨17, true, (38563/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 1, 66, 2, 68, 12, 8], ⟨167, true, (61519/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [48, 0, 21, 64, 65, 63, 29], ⟨579, true, (127231/1000000)⟩⟩]
def state45 : List Endpoint := [⟨579, true, (127231/1000000)⟩, ⟨167, true, (61519/500000)⟩, ⟨17, true, (38563/250000)⟩, ⟨479, true, (54971/500000)⟩, ⟨347, true, (35341/200000)⟩, ⟨126, true, (4763/31250)⟩, ⟨16, true, (72861/500000)⟩, ⟨679, true, (102301/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [48, 7, 3, 22, 35, 5, 28], ⟨127, true, (211719/1000000)⟩⟩, ⟨.polynomial 41, [75, 2], ⟨124, true, (90361/125000)⟩⟩, ⟨.polynomial 42, [76, 9], ⟨249, true, (702151/1000000)⟩⟩, ⟨.polynomial 44, [49, 9, 73], ⟨13, true, (5367/15625)⟩⟩, ⟨.polynomial 46, [87, 6, 69], ⟨14, true, (85063/250000)⟩⟩, ⟨.polynomial 47, [89, 84, 16], ⟨48, true, (10329/31250)⟩⟩, ⟨.polynomial 49, [81, 5, 25], ⟨125, true, (101989/250000)⟩⟩, ⟨.polynomial 50, [82, 28, 7], ⟨259, true, (375283/1000000)⟩⟩]
def state46 : List Endpoint := [⟨259, true, (375283/1000000)⟩, ⟨125, true, (101989/250000)⟩, ⟨48, true, (10329/31250)⟩, ⟨14, true, (85063/250000)⟩, ⟨13, true, (5367/15625)⟩, ⟨249, true, (702151/1000000)⟩, ⟨124, true, (90361/125000)⟩, ⟨127, true, (211719/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 51, [73, 30, 9], ⟨146, true, (21437/62500)⟩⟩, ⟨.polynomial 52, [28, 72, 10], ⟨156, true, (12771/40000)⟩⟩, ⟨.polynomial 53, [73, 10, 17], ⟨569, true, (80633/250000)⟩⟩, ⟨.polynomial 54, [96, 91, 7, 23, 71], ⟨15, true, (143543/1000000)⟩⟩, ⟨.polynomial 4, [10, 88, 89, 5, 66], ⟨126, true, (76209/500000)⟩⟩, ⟨.polynomial 5, [90, 5, 10, 89, 67], ⟨269, true, (145219/1000000)⟩⟩, ⟨.polynomial 60, [30, 40, 11, 79, 67], ⟨479, true, (109943/1000000)⟩⟩, ⟨.polynomial 10, [101, 41, 95, 13, 74], ⟨129, true, (50771/500000)⟩⟩]
def state47 : List Endpoint := [⟨129, true, (50771/500000)⟩, ⟨479, true, (109943/1000000)⟩, ⟨269, true, (145219/1000000)⟩, ⟨126, true, (76209/500000)⟩, ⟨15, true, (143543/1000000)⟩, ⟨569, true, (80633/250000)⟩, ⟨156, true, (12771/40000)⟩, ⟨146, true, (21437/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨129, true, (50771/500000)⟩, ⟨479, true, (109943/1000000)⟩, ⟨269, true, (145219/1000000)⟩, ⟨126, true, (76209/500000)⟩, ⟨15, true, (143543/1000000)⟩, ⟨569, true, (80633/250000)⟩, ⟨156, true, (12771/40000)⟩, ⟨146, true, (21437/62500)⟩, ⟨48, true, (10329/31250)⟩, ⟨14, true, (85063/250000)⟩, ⟨13, true, (5367/15625)⟩, ⟨124, true, (90361/125000)⟩, ⟨127, true, (211719/1000000)⟩, ⟨167, true, (61519/500000)⟩, ⟨17, true, (38563/250000)⟩, ⟨16, true, (72861/500000)⟩, ⟨679, true, (102301/1000000)⟩, ⟨236, true, (127581/1000000)⟩, ⟨179, true, (47943/500000)⟩, ⟨248, true, (116123/1000000)⟩, ⟨247, true, (156477/500000)⟩, ⟨245, true, (374389/1000000)⟩, ⟨234, true, (35297/250000)⟩, ⟨456, true, (188389/1000000)⟩, ⟨149, true, (49631/500000)⟩, ⟨138, true, (122737/1000000)⟩, ⟨368, true, (19231/200000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨38, true, (24449/250000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (201399/500000)⟩, ⟨349, false, (12992581853/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (31977477/62750000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113688911/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14, 15, 17, 18, 22, 23, 24, 25, 29, 32, 33, 36, 39, 42, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 100, 102, 103] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 11, [10, 43, 59, 50, 40], ⟨139, true, (120209/1000000)⟩⟩, ⟨.polynomial 55, [50, 28, 27, 5, 26, 61, 42], ⟨168, true, (128481/1000000)⟩⟩, ⟨.polynomial 14, [52, 60, 8, 30, 51, 29, 41], ⟨356, true, (95077/500000)⟩⟩, ⟨.polynomial 15, [21, 25, 50, 14, 2, 23, 38], ⟨137, true, (33767/250000)⟩⟩, ⟨.polynomial 20, [60, 0, 57, 56, 24, 53, 42], ⟨467, true, (31739/250000)⟩⟩, ⟨.polynomial 56, [58, 29, 21, 16, 7, 49, 37], ⟨279, true, (31011/200000)⟩⟩, ⟨.polynomial 57, [57, 9, 25, 55, 63, 13, 39], ⟨234, true, (141193/1000000)⟩⟩, ⟨.polynomial 59, [24, 10, 56], ⟨123, true, (372999/1000000)⟩⟩]
def state48 : List Endpoint := [⟨123, true, (372999/1000000)⟩, ⟨234, true, (141193/1000000)⟩, ⟨279, true, (31011/200000)⟩, ⟨467, true, (31739/250000)⟩, ⟨137, true, (33767/250000)⟩, ⟨356, true, (95077/500000)⟩, ⟨168, true, (128481/1000000)⟩, ⟨139, true, (120209/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 33, [64, 61, 3], ⟨247, true, (78239/250000)⟩⟩, ⟨.polynomial 35, [53, 4, 22], ⟨146, true, (171497/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [51, 7, 70, 39, 18, 61, 56], ⟨468, true, (144531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 8, 71, 40, 70, 10, 54], ⟨169, true, (5083/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [51, 10, 70, 27, 75, 4, 69], ⟨236, true, (63791/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 62, 16, 0, 7, 60, 31], ⟨679, true, (51151/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [44, 62, 67, 1, 76, 24, 28], ⟨16, true, (36433/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [51, 59, 27, 6, 8, 67], ⟨347, true, (88353/500000)⟩⟩]
def state49 : List Endpoint := [⟨347, true, (88353/500000)⟩, ⟨16, true, (36433/250000)⟩, ⟨679, true, (51151/500000)⟩, ⟨236, true, (63791/500000)⟩, ⟨169, true, (5083/50000)⟩, ⟨468, true, (144531/1000000)⟩, ⟨146, true, (171497/500000)⟩, ⟨247, true, (78239/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨347, true, (88353/500000)⟩, ⟨16, true, (36433/250000)⟩, ⟨679, true, (51151/500000)⟩, ⟨236, true, (63791/500000)⟩, ⟨169, true, (5083/50000)⟩, ⟨468, true, (144531/1000000)⟩, ⟨146, true, (171497/500000)⟩, ⟨279, true, (31011/200000)⟩, ⟨467, true, (31739/250000)⟩, ⟨129, true, (50771/500000)⟩, ⟨479, true, (109943/1000000)⟩, ⟨126, true, (76209/500000)⟩, ⟨569, true, (80633/250000)⟩, ⟨14, true, (85063/250000)⟩, ⟨13, true, (5367/15625)⟩, ⟨124, true, (90361/125000)⟩, ⟨179, true, (47943/500000)⟩, ⟨245, true, (374389/1000000)⟩, ⟨456, true, (188389/1000000)⟩, ⟨149, true, (49631/500000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨349, false, (12992581853/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 10, 11, 16, 17, 19, 21, 25, 26, 27, 34, 37, 39, 40, 43, 45, 46, 47, 48, 50, 51, 53, 58, 59, 60, 61, 63, 64, 65, 69, 70, 71, 72, 74, 75, 77, 78] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [25, 10, 32, 0, 14, 13, 40], ⟨17, true, (154259/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [26, 11, 33, 1, 35, 7, 5], ⟨167, true, (123039/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 0, 10, 32, 33, 31, 14], ⟨579, true, (1988/15625)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [26, 5, 13, 11, 18, 14, 12], ⟨127, true, (211721/1000000)⟩⟩, ⟨.polynomial 41, [39, 2], ⟨124, true, (722889/1000000)⟩⟩, ⟨.polynomial 42, [40, 7], ⟨249, true, (87769/125000)⟩⟩, ⟨.polynomial 44, [27, 7, 40], ⟨13, true, (171749/500000)⟩⟩, ⟨.polynomial 47, [48, 46, 12], ⟨48, true, (330531/1000000)⟩⟩]
def state50 : List Endpoint := [⟨48, true, (330531/1000000)⟩, ⟨13, true, (171749/500000)⟩, ⟨249, true, (87769/125000)⟩, ⟨124, true, (722889/1000000)⟩, ⟨127, true, (211721/1000000)⟩, ⟨579, true, (1988/15625)⟩, ⟨167, true, (123039/1000000)⟩, ⟨17, true, (154259/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 50, [44, 15, 5], ⟨259, true, (375287/1000000)⟩⟩, ⟨.polynomial 53, [37, 6, 11], ⟨569, true, (161267/500000)⟩⟩, ⟨.polynomial 5, [48, 1, 4, 47, 37], ⟨269, true, (7261/50000)⟩⟩, ⟨.polynomial 56, [46, 30, 13, 6, 0, 41, 35], ⟨279, true, (9691/62500)⟩⟩, ⟨.polynomial 58, [29, 28, 43, 8, 3, 42, 38], ⟨157, true, (103241/1000000)⟩⟩, ⟨.polynomial 34, [49, 9, 0], ⟨125, true, (203981/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [36, 47, 49, 17, 56, 7, 13], ⟨16, true, (29147/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [42, 33, 52, 53, 10, 1], ⟨126, true, (152419/1000000)⟩⟩]
def state51 : List Endpoint := [⟨126, true, (152419/1000000)⟩, ⟨16, true, (29147/200000)⟩, ⟨125, true, (203981/500000)⟩, ⟨157, true, (103241/1000000)⟩, ⟨279, true, (9691/62500)⟩, ⟨269, true, (7261/50000)⟩, ⟨569, true, (161267/500000)⟩, ⟨259, true, (375287/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨126, true, (152419/1000000)⟩, ⟨16, true, (29147/200000)⟩, ⟨279, true, (9691/62500)⟩, ⟨569, true, (161267/500000)⟩, ⟨48, true, (330531/1000000)⟩, ⟨249, true, (87769/125000)⟩, ⟨124, true, (722889/1000000)⟩, ⟨679, true, (51151/500000)⟩, ⟨236, true, (63791/500000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨36, true, (52383/500000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 4, 6, 8, 10, 11, 18, 19, 36, 37, 45, 50, 53] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 44, [10, 1, 12], ⟨13, true, (343501/1000000)⟩⟩, ⟨.polynomial 48, [9, 1, 13], ⟨123, true, (373001/1000000)⟩⟩]
def state52 : List Endpoint := [⟨123, true, (373001/1000000)⟩, ⟨13, true, (343501/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-343501/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-330531/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-694271/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-373001/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-87769/125000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-722889/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-161267/500000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-9691/62500),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-51151/500000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (343501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((343501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (330531/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((330531/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (694271/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((694271/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (373001/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((373001/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (87769/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((87769/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (722889/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((722889/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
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
  · have he := hb (⟨569, true, (161267/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((161267/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (9691/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((9691/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (51151/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((51151/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(484591/1000000)), ((31/251),(442599/1000000)), ((274533/500000),(220/251)), ((221453/500000),(220/251)), ((26353/50000),(220/251)), ((15023/25000),(220/251)), ((303877/1000000),(110777/200000)), ((43301/200000),(466513/1000000)), ((294677/1000000),(83581/125000)), ((115879/250000),(156699/200000)), ((29319/40000),1), ((31/251),(469241/1000000)), ((31/251),(232417/500000)), ((381629/500000),1)]

def box0 : Box := [((31/251),(484591/1000000)), ((31/251),(112163/250000)), ((274533/500000),(220/251)), ((221407/500000),(220/251)), ((526933/1000000),(220/251)), ((298947/500000),(220/251)), ((59827/200000),(110777/200000)), ((43301/200000),(94251/200000)), ((333/1250),(83581/125000)), ((115879/250000),(156699/200000)), ((29319/40000),1), ((31/251),(484233/1000000)), ((31/251),(478787/1000000)), ((380329/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(484591/1000000)⟩, ⟨1,3,true,(221407/500000)⟩, ⟨2,10,true,(29319/40000)⟩, ⟨3,2,true,(274533/500000)⟩, ⟨4,13,true,(47289/62500)⟩, ⟨5,5,true,(298947/500000)⟩, ⟨6,13,true,(380329/500000)⟩, ⟨7,4,true,(526933/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(484591/1000000)), ((31/251),(221317/500000)), ((274533/500000),(220/251)), ((221453/500000),(220/251)), ((526933/1000000),(220/251)), ((600903/1000000),(220/251)), ((303849/1000000),(110777/200000)), ((43301/200000),(94251/200000)), ((146723/500000),(83581/125000)), ((115879/250000),(156699/200000)), ((29319/40000),1), ((31/251),(18773/40000)), ((31/251),(232417/500000)), ((380329/500000),1)]
def cutGroup1 : List Cut := [⟨7,12,false,(232417/500000)⟩, ⟨8,8,true,(278561/1000000)⟩, ⟨9,8,true,(146723/500000)⟩, ⟨10,1,false,(221317/500000)⟩, ⟨10,6,true,(303849/1000000)⟩, ⟨1,3,true,(221453/500000)⟩, ⟨2,11,false,(18773/40000)⟩, ⟨5,5,true,(600903/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(484591/1000000)), ((31/251),(442599/1000000)), ((274533/500000),(220/251)), ((221453/500000),(220/251)), ((26353/50000),(220/251)), ((15023/25000),(220/251)), ((303877/1000000),(110777/200000)), ((43301/200000),(466541/1000000)), ((294677/1000000),(83581/125000)), ((115879/250000),(156699/200000)), ((29319/40000),1), ((31/251),(469241/1000000)), ((31/251),(232417/500000)), ((763243/1000000),1)]
def cutGroup2 : List Cut := [⟨6,13,true,(763243/1000000)⟩, ⟨7,4,true,(26353/50000)⟩, ⟨11,7,false,(466541/1000000)⟩, ⟨9,8,true,(294677/1000000)⟩, ⟨10,1,false,(442599/1000000)⟩, ⟨10,6,true,(303877/1000000)⟩, ⟨2,11,false,(469241/1000000)⟩, ⟨5,5,true,(15023/25000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨6,13,true,(381629/500000)⟩, ⟨11,7,false,(466513/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS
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
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  exact coordinate_bounds p hbox hs hstate52


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true] ++ base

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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-31205753348857/251000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-137126785991/3921875000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((331034161/20000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4737560309771/62750000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1756959652641/25100000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1675152391733/62750000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-4688541561/100000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-191736449703/1568750000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1475408252641/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((798374864167/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,9) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨469, false, (41861126963/63001000000)⟩, ⟨349, false, (25954358727/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (52051164221/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26126745161043/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26008436677/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (165169768505741/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3829928323677/12550000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (3330641581/31500500000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (66487123/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (362712/784375)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (114835530869/313750000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (41861126963/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((41861126963/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (25954358727/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25954358727/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52051164221/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52051164221/63001000000))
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
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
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
    cap_seed hs (0,5,6) false (26126745161043/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((26126745161043/50200000000000))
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
    cap_seed hs (0,3,9) true (26008436677/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((26008436677/31500500000))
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
    cap_seed hs (0,2,4) true (165169768505741/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((165169768505741/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3829928323677/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3829928323677/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (3330641581/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-3330641581/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (66487123/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-66487123/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (362712/784375) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-362712/784375))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (114835530869/313750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-114835530869/313750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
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
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 71, 65], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [54, 49, 36], ⟨245, true, (72933/250000)⟩⟩, ⟨.polynomial 2, [75, 62, 72, 67, 15], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [62, 54, 59, 57, 6], ⟨234, true, (27381/250000)⟩⟩, ⟨.polynomial 4, [58, 52, 57, 53, 11], ⟨126, true, (14287/100000)⟩⟩, ⟨.polynomial 5, [58, 51, 55, 53, 12], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [82, 47, 79, 62, 16], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [80, 47, 4, 49, 26], ⟨356, true, (180663/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (180663/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (14287/100000)⟩, ⟨234, true, (27381/250000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨245, true, (72933/250000)⟩, ⟨356, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 46, 49, 48, 7], ⟨138, true, (28701/250000)⟩⟩, ⟨.polynomial 9, [82, 35, 73, 1, 23], ⟨357, true, (156293/1000000)⟩⟩, ⟨.polynomial 10, [84, 41, 72, 64, 27], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [83, 38, 73, 53, 26], ⟨139, true, (22793/200000)⟩⟩, ⟨.polynomial 12, [5, 46, 75, 55, 28], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [63, 40, 2, 46, 17], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [56, 74, 44, 7, 54, 77, 26], ⟨356, true, (187161/1000000)⟩⟩, ⟨.polynomial 15, [38, 11, 52, 69, 3, 67, 20], ⟨137, true, (60767/500000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (60767/500000)⟩, ⟨356, true, (187161/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (22793/200000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (156293/1000000)⟩, ⟨138, true, (28701/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [88, 64, 56, 91, 13, 65, 26], ⟨16, true, (119099/1000000)⟩⟩, ⟨.polynomial 17, [85, 8, 77, 61, 83, 57, 36], ⟨468, true, (120651/1000000)⟩⟩, ⟨.polynomial 18, [83, 9, 78, 60, 81, 58, 37], ⟨568, true, (8839/40000)⟩⟩, ⟨.polynomial 19, [17, 59, 67, 63, 72, 61, 28], ⟨456, true, (4523/25000)⟩⟩, ⟨.polynomial 20, [73, 4, 65, 64, 72, 60, 29], ⟨467, true, (76/625)⟩⟩, ⟨.polynomial 21, [78, 7, 58, 75, 76, 53, 23], ⟨279, true, (26869/200000)⟩⟩, ⟨.polynomial 22, [9, 83, 85, 61, 15, 48, 42], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 23, [77, 45, 9, 68, 12, 2, 28], ⟨167, true, (97489/1000000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (97489/1000000)⟩, ⟨678, true, (47159/500000)⟩, ⟨279, true, (26869/200000)⟩, ⟨467, true, (76/625)⟩, ⟨456, true, (4523/25000)⟩, ⟨568, true, (8839/40000)⟩, ⟨468, true, (120651/1000000)⟩, ⟨16, true, (119099/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [78, 46, 56, 18, 76, 48, 24], ⟨127, true, (154541/1000000)⟩⟩, ⟨.polynomial 25, [45, 89, 15], ⟨37, false, (313601/500000)⟩⟩, ⟨.polynomial 26, [23, 9, 66], ⟨13, true, (157669/500000)⟩⟩, ⟨.polynomial 27, [24, 88, 66], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 28, [96, 88, 10], ⟨48, true, (306651/1000000)⟩⟩, ⟨.polynomial 29, [87, 77, 14], ⟨235, true, (373161/1000000)⟩⟩, ⟨.polynomial 30, [83, 78, 10], ⟨245, true, (9173/25000)⟩⟩, ⟨.polynomial 31, [84, 76, 10], ⟨247, true, (769/2500)⟩⟩]
def state3 : List Endpoint := [⟨247, true, (769/2500)⟩, ⟨245, true, (9173/25000)⟩, ⟨235, true, (373161/1000000)⟩, ⟨48, true, (306651/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨13, true, (157669/500000)⟩, ⟨37, false, (313601/500000)⟩, ⟨127, true, (154541/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨247, true, (769/2500)⟩, ⟨245, true, (9173/25000)⟩, ⟨235, true, (373161/1000000)⟩, ⟨48, true, (306651/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨13, true, (157669/500000)⟩, ⟨37, false, (313601/500000)⟩, ⟨127, true, (154541/1000000)⟩, ⟨167, true, (97489/1000000)⟩, ⟨678, true, (47159/500000)⟩, ⟨279, true, (26869/200000)⟩, ⟨467, true, (76/625)⟩, ⟨456, true, (4523/25000)⟩, ⟨568, true, (8839/40000)⟩, ⟨356, true, (187161/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (22793/200000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (156293/1000000)⟩, ⟨138, true, (28701/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (14287/100000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨349, false, (25954358727/31500500000)⟩, ⟨128, false, (52051164221/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26126745161043/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26008436677/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (165169768505741/251000000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3829928323677/12550000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66487123/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (362712/784375)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 25, 27, 29, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 57, 58, 59, 60, 61, 64, 65, 66, 68, 69, 71, 72, 74, 75, 76, 77, 79, 80, 82, 85, 86, 88, 92, 93, 94, 96, 97, 99, 100, 101, 105, 106, 108] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [49, 11, 8], ⟨146, true, (312089/1000000)⟩⟩, ⟨.polynomial 33, [4, 44], ⟨248, true, (109397/1000000)⟩⟩, ⟨.polynomial 34, [7, 8], ⟨17, true, (30501/250000)⟩⟩, ⟨.polynomial 35, [47, 39], ⟨59, true, (68529/500000)⟩⟩, ⟨.polynomial 36, [6, 33], ⟨234, true, (30367/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 19, 75, 28, 8, 62, 56], ⟨468, true, (138621/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [48, 20, 76, 29, 74, 23, 52], ⟨169, true, (99673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [49, 26, 76, 11, 75, 24, 53], ⟨179, true, (11903/125000)⟩⟩]
def state4 : List Endpoint := [⟨179, true, (11903/125000)⟩, ⟨169, true, (99673/1000000)⟩, ⟨468, true, (138621/1000000)⟩, ⟨234, true, (30367/250000)⟩, ⟨59, true, (68529/500000)⟩, ⟨17, true, (30501/250000)⟩, ⟨248, true, (109397/1000000)⟩, ⟨146, true, (312089/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [44, 53, 75, 77, 82, 22], ⟨357, true, (31491/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [44, 22, 75, 79, 83, 30], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [45, 23, 76, 80, 86, 12, 75], ⟨236, true, (61363/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [46, 24, 77, 81, 53, 27], ⟨356, false, (473389/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [47, 25, 78, 82, 46, 59], ⟨168, false, (200513/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [44, 68, 35, 2, 23, 66, 5], ⟨679, true, (99239/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [44, 68, 73, 3, 89, 19, 11], ⟨16, true, (67041/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [44, 27, 76, 78, 43, 67], ⟨146, false, (77947/125000)⟩⟩]
def state5 : List Endpoint := [⟨146, false, (77947/125000)⟩, ⟨16, true, (67041/500000)⟩, ⟨679, true, (99239/1000000)⟩, ⟨168, false, (200513/500000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨236, true, (61363/500000)⟩, ⟨36, true, (1634/15625)⟩, ⟨357, true, (31491/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [45, 28, 77, 79, 43, 66], ⟨469, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [45, 16, 39, 80, 82, 74, 37], ⟨368, true, (95313/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [46, 67, 25, 18, 51, 49], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [47, 68, 26, 19, 14, 77], ⟨347, true, (43793/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [48, 69, 27, 20, 82, 35], ⟨479, true, (10793/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [45, 0, 74, 1, 26, 94, 89], ⟨17, true, (143119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [46, 1, 75, 2, 77, 21, 15], ⟨167, true, (119147/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 0, 34, 72, 73, 69, 67], ⟨579, true, (6037/50000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (6037/50000)⟩, ⟨167, true, (119147/1000000)⟩, ⟨17, true, (143119/1000000)⟩, ⟨479, true, (10793/100000)⟩, ⟨347, true, (43793/250000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (95313/1000000)⟩, ⟨469, false, (627687/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [7, 10, 3, 35, 88, 46, 42], ⟨127, true, (12463/62500)⟩⟩, ⟨.polynomial 37, [70, 34], ⟨58, true, (86771/125000)⟩⟩, ⟨.polynomial 38, [85, 3], ⟨124, true, (718997/1000000)⟩⟩, ⟨.polynomial 39, [86, 13], ⟨249, true, (699089/1000000)⟩⟩, ⟨.polynomial 40, [18, 13, 83], ⟨13, true, (165829/500000)⟩⟩, ⟨.polynomial 41, [19, 96, 83], ⟨37, true, (18161/62500)⟩⟩, ⟨.polynomial 42, [101, 8, 79], ⟨14, true, (329119/1000000)⟩⟩, ⟨.polynomial 43, [103, 97, 25], ⟨48, true, (324621/1000000)⟩⟩]
def state7 : List Endpoint := [⟨48, true, (324621/1000000)⟩, ⟨14, true, (329119/1000000)⟩, ⟨37, true, (18161/62500)⟩, ⟨13, true, (165829/500000)⟩, ⟨249, true, (699089/1000000)⟩, ⟨124, true, (718997/1000000)⟩, ⟨58, true, (86771/125000)⟩, ⟨127, true, (12463/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨48, true, (324621/1000000)⟩, ⟨14, true, (329119/1000000)⟩, ⟨37, true, (18161/62500)⟩, ⟨13, true, (165829/500000)⟩, ⟨249, true, (699089/1000000)⟩, ⟨124, true, (718997/1000000)⟩, ⟨58, true, (86771/125000)⟩, ⟨127, true, (12463/62500)⟩, ⟨579, true, (6037/50000)⟩, ⟨167, true, (119147/1000000)⟩, ⟨17, true, (143119/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (95313/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨16, true, (67041/500000)⟩, ⟨679, true, (99239/1000000)⟩, ⟨168, false, (200513/500000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨236, true, (61363/500000)⟩, ⟨36, true, (1634/15625)⟩, ⟨357, true, (31491/200000)⟩, ⟨179, true, (11903/125000)⟩, ⟨59, true, (68529/500000)⟩, ⟨248, true, (109397/1000000)⟩, ⟨247, true, (769/2500)⟩, ⟨245, true, (9173/25000)⟩, ⟨279, true, (26869/200000)⟩, ⟨467, true, (76/625)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨126, true, (14287/100000)⟩, ⟨349, false, (25954358727/31500500000)⟩, ⟨128, false, (52051164221/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26126745161043/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26008436677/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (165169768505741/251000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66487123/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (362712/784375)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 30, 32, 33, 42, 43, 47, 48, 54, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 44, [19, 31, 58], ⟨123, true, (89649/250000)⟩⟩, ⟨.polynomial 45, [64, 8, 53], ⟨125, true, (6022/15625)⟩⟩, ⟨.polynomial 46, [65, 29, 10], ⟨259, true, (69617/200000)⟩⟩, ⟨.polynomial 47, [56, 31, 12], ⟨146, true, (333747/1000000)⟩⟩, ⟨.polynomial 48, [56, 54, 13], ⟨156, true, (305147/1000000)⟩⟩, ⟨.polynomial 49, [55, 13, 21], ⟨569, true, (312979/1000000)⟩⟩, ⟨.polynomial 50, [80, 75, 9, 29, 52], ⟨15, true, (66613/500000)⟩⟩, ⟨.polynomial 3, [6, 31, 73, 12, 40], ⟨234, true, (25683/200000)⟩⟩]
def state8 : List Endpoint := [⟨234, true, (25683/200000)⟩, ⟨15, true, (66613/500000)⟩, ⟨569, true, (312979/1000000)⟩, ⟨156, true, (305147/1000000)⟩, ⟨146, true, (333747/1000000)⟩, ⟨259, true, (69617/200000)⟩, ⟨125, true, (6022/15625)⟩, ⟨123, true, (89649/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 4, [13, 72, 73, 6, 45], ⟨126, true, (74427/500000)⟩⟩, ⟨.polynomial 5, [74, 6, 13, 73, 46], ⟨269, true, (7057/50000)⟩⟩, ⟨.polynomial 6, [86, 40, 84, 76, 49], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 8, [70, 23, 41, 69, 29], ⟨138, true, (125863/1000000)⟩⟩, ⟨.polynomial 10, [87, 41, 81, 17, 57], ⟨129, true, (10087/100000)⟩⟩, ⟨.polynomial 11, [16, 64, 82, 72, 56], ⟨139, true, (60693/500000)⟩⟩, ⟨.polynomial 12, [3, 69, 20, 74, 58], ⟨358, true, (24453/250000)⟩⟩, ⟨.polynomial 13, [19, 66, 2, 69, 49], ⟨149, true, (98801/1000000)⟩⟩]
def state9 : List Endpoint := [⟨149, true, (98801/1000000)⟩, ⟨358, true, (24453/250000)⟩, ⟨139, true, (60693/500000)⟩, ⟨129, true, (10087/100000)⟩, ⟨138, true, (125863/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨269, true, (7057/50000)⟩, ⟨126, true, (74427/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [74, 22, 28, 9, 4, 87, 64], ⟨168, true, (25641/200000)⟩⟩, ⟨.polynomial 14, [76, 84, 12, 6, 75, 23, 57], ⟨356, true, (190793/1000000)⟩⟩, ⟨.polynomial 15, [40, 10, 74, 23, 4, 43, 53], ⟨137, true, (132839/1000000)⟩⟩, ⟨.polynomial 18, [90, 7, 86, 78, 25, 77, 66], ⟨568, true, (112837/500000)⟩⟩, ⟨.polynomial 19, [46, 78, 84, 81, 85, 79, 58], ⟨456, true, (38303/200000)⟩⟩, ⟨.polynomial 20, [86, 2, 83, 82, 46, 79, 59], ⟨467, true, (127223/1000000)⟩⟩, ⟨.polynomial 52, [84, 6, 38, 27, 12, 75, 36], ⟨279, true, (150209/1000000)⟩⟩, ⟨.polynomial 53, [83, 14, 47, 81, 89, 19, 40], ⟨234, true, (137287/1000000)⟩⟩]
def state10 : List Endpoint := [⟨234, true, (137287/1000000)⟩, ⟨279, true, (150209/1000000)⟩, ⟨467, true, (127223/1000000)⟩, ⟨456, true, (38303/200000)⟩, ⟨568, true, (112837/500000)⟩, ⟨137, true, (132839/1000000)⟩, ⟨356, true, (190793/1000000)⟩, ⟨168, true, (25641/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [50, 46, 78, 31, 21, 77, 59], ⟨157, true, (48977/500000)⟩⟩, ⟨.polynomial 22, [10, 93, 31, 82, 14, 75, 73], ⟨678, true, (94407/1000000)⟩⟩, ⟨.polynomial 55, [45, 17, 84], ⟨123, true, (18229/50000)⟩⟩, ⟨.polynomial 30, [92, 91, 6], ⟨245, true, (75503/200000)⟩⟩, ⟨.polynomial 31, [93, 90, 6], ⟨247, true, (313223/1000000)⟩⟩, ⟨.polynomial 56, [92, 36, 4], ⟨125, true, (195181/500000)⟩⟩, ⟨.polynomial 32, [83, 8, 39], ⟨146, true, (33937/100000)⟩⟩, ⟨.polynomial 33, [31, 80], ⟨248, true, (115807/1000000)⟩⟩]
def state11 : List Endpoint := [⟨248, true, (115807/1000000)⟩, ⟨146, true, (33937/100000)⟩, ⟨125, true, (195181/500000)⟩, ⟨247, true, (313223/1000000)⟩, ⟨245, true, (75503/200000)⟩, ⟨123, true, (18229/50000)⟩, ⟨678, true, (94407/1000000)⟩, ⟨157, true, (48977/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 35, [26, 74], ⟨59, true, (123/800)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [81, 15, 104, 53, 33, 93, 88], ⟨468, true, (71709/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 16, 105, 54, 103, 20, 85], ⟨169, true, (20407/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 56, 105, 37, 104, 21, 86], ⟨179, true, (96011/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [78, 86, 104, 106, 110, 18], ⟨357, true, (19763/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [78, 17, 104, 108, 111, 26], ⟨36, true, (52381/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [79, 18, 105, 109, 86, 23], ⟨356, false, (5917/12500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [79, 22, 106, 54, 115, 12, 105], ⟨236, true, (63271/500000)⟩⟩]
def state12 : List Endpoint := [⟨236, true, (63271/500000)⟩, ⟨356, false, (5917/12500)⟩, ⟨36, true, (52381/500000)⟩, ⟨357, true, (19763/125000)⟩, ⟨179, true, (96011/1000000)⟩, ⟨169, true, (20407/200000)⟩, ⟨468, true, (71709/500000)⟩, ⟨59, true, (123/800)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨236, true, (63271/500000)⟩, ⟨356, false, (5917/12500)⟩, ⟨36, true, (52381/500000)⟩, ⟨357, true, (19763/125000)⟩, ⟨179, true, (96011/1000000)⟩, ⟨169, true, (20407/200000)⟩, ⟨468, true, (71709/500000)⟩, ⟨59, true, (123/800)⟩, ⟨248, true, (115807/1000000)⟩, ⟨146, true, (33937/100000)⟩, ⟨125, true, (195181/500000)⟩, ⟨247, true, (313223/1000000)⟩, ⟨245, true, (75503/200000)⟩, ⟨678, true, (94407/1000000)⟩, ⟨157, true, (48977/500000)⟩, ⟨234, true, (137287/1000000)⟩, ⟨279, true, (150209/1000000)⟩, ⟨467, true, (127223/1000000)⟩, ⟨456, true, (38303/200000)⟩, ⟨149, true, (98801/1000000)⟩, ⟨358, true, (24453/250000)⟩, ⟨129, true, (10087/100000)⟩, ⟨138, true, (125863/1000000)⟩, ⟨126, true, (74427/500000)⟩, ⟨569, true, (312979/1000000)⟩, ⟨14, true, (329119/1000000)⟩, ⟨13, true, (165829/500000)⟩, ⟨249, true, (699089/1000000)⟩, ⟨124, true, (718997/1000000)⟩, ⟨127, true, (12463/62500)⟩, ⟨17, true, (143119/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (200513/500000)⟩, ⟨349, false, (25954358727/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26126745161043/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26008436677/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (165169768505741/251000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66487123/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (362712/784375)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 24, 25, 27, 28, 31, 34, 41, 43, 44, 45, 47, 50, 51, 53, 54, 57, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [40, 59, 23, 0, 16, 57, 4], ⟨679, true, (50819/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [32, 59, 64, 1, 77, 27, 31], ⟨16, true, (141371/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [41, 20, 67, 68, 30, 12], ⟨126, true, (74761/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [41, 12, 0, 69, 70, 64, 25], ⟨368, true, (48243/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [42, 58, 33, 15, 19, 66], ⟨347, true, (179817/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [43, 59, 34, 16, 32, 24], ⟨479, true, (109483/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [41, 0, 63, 1, 32, 31, 76], ⟨17, true, (151363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 1, 64, 2, 66, 16, 12], ⟨167, true, (6139/50000)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (6139/50000)⟩, ⟨17, true, (151363/1000000)⟩, ⟨479, true, (109483/1000000)⟩, ⟨347, true, (179817/1000000)⟩, ⟨368, true, (48243/500000)⟩, ⟨126, true, (74761/500000)⟩, ⟨16, true, (141371/1000000)⟩, ⟨679, true, (50819/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [41, 0, 25, 62, 63, 61, 32], ⟨579, true, (125807/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [41, 8, 3, 26, 37, 6, 30], ⟨127, true, (104723/500000)⟩⟩, ⟨.polynomial 37, [62, 23], ⟨58, true, (694257/1000000)⟩⟩, ⟨.polynomial 38, [74, 3], ⟨124, true, (72263/100000)⟩⟩, ⟨.polynomial 39, [75, 11], ⟨249, true, (43843/62500)⟩⟩, ⟨.polynomial 40, [15, 11, 72], ⟨13, true, (339133/1000000)⟩⟩, ⟨.polynomial 41, [16, 83, 72], ⟨37, true, (145381/500000)⟩⟩, ⟨.polynomial 42, [88, 8, 69], ⟨14, true, (337363/1000000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (337363/1000000)⟩, ⟨37, true, (145381/500000)⟩, ⟨13, true, (339133/1000000)⟩, ⟨249, true, (43843/62500)⟩, ⟨124, true, (72263/100000)⟩, ⟨58, true, (694257/1000000)⟩, ⟨127, true, (104723/500000)⟩, ⟨579, true, (125807/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 43, [90, 84, 22], ⟨48, true, (164709/500000)⟩⟩, ⟨.polynomial 45, [81, 7, 31], ⟨125, true, (1001/2500)⟩⟩, ⟨.polynomial 46, [82, 34, 9], ⟨259, true, (46127/125000)⟩⟩, ⟨.polynomial 47, [73, 36, 11], ⟨146, true, (343003/1000000)⟩⟩, ⟨.polynomial 48, [34, 72, 12], ⟨156, true, (156867/500000)⟩⟩, ⟨.polynomial 49, [73, 12, 20], ⟨569, true, (64089/200000)⟩⟩, ⟨.polynomial 50, [97, 92, 8, 29, 70], ⟨15, true, (141323/1000000)⟩⟩, ⟨.polynomial 4, [11, 88, 89, 5, 62], ⟨126, true, (37841/250000)⟩⟩]
def state15 : List Endpoint := [⟨126, true, (37841/250000)⟩, ⟨15, true, (141323/1000000)⟩, ⟨569, true, (64089/200000)⟩, ⟨156, true, (156867/500000)⟩, ⟨146, true, (343003/1000000)⟩, ⟨259, true, (46127/125000)⟩, ⟨125, true, (1001/2500)⟩, ⟨48, true, (164709/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 5, [90, 5, 11, 89, 63], ⟨269, true, (28857/200000)⟩⟩, ⟨.polynomial 6, [102, 45, 100, 92, 66], ⟨38, true, (19559/200000)⟩⟩, ⟨.polynomial 8, [86, 22, 46, 85, 27], ⟨138, true, (63601/500000)⟩⟩, ⟨.polynomial 10, [103, 46, 97, 15, 74], ⟨129, true, (101453/1000000)⟩⟩, ⟨.polynomial 11, [14, 81, 98, 88, 73], ⟨139, true, (122439/1000000)⟩⟩, ⟨.polynomial 12, [3, 85, 18, 90, 75], ⟨358, true, (3057/31250)⟩⟩, ⟨.polynomial 13, [17, 83, 2, 85, 66], ⟨149, true, (99169/1000000)⟩⟩, ⟨.polynomial 51, [90, 20, 27, 8, 4, 103, 81], ⟨168, true, (129711/1000000)⟩⟩]
def state16 : List Endpoint := [⟨168, true, (129711/1000000)⟩, ⟨149, true, (99169/1000000)⟩, ⟨358, true, (3057/31250)⟩, ⟨139, true, (122439/1000000)⟩, ⟨129, true, (101453/1000000)⟩, ⟨138, true, (63601/500000)⟩, ⟨38, true, (19559/200000)⟩, ⟨269, true, (28857/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 14, [92, 100, 11, 6, 91, 21, 74], ⟨356, true, (47981/250000)⟩⟩, ⟨.polynomial 15, [37, 48, 90, 21, 4, 44, 70], ⟨137, true, (135467/1000000)⟩⟩, ⟨.polynomial 18, [106, 7, 102, 94, 23, 93, 83], ⟨568, true, (56563/250000)⟩⟩, ⟨.polynomial 19, [47, 94, 100, 97, 101, 95, 75], ⟨456, true, (12063/62500)⟩⟩, ⟨.polynomial 20, [102, 2, 99, 98, 47, 95, 76], ⟨467, true, (25677/200000)⟩⟩, ⟨.polynomial 52, [100, 6, 36, 25, 12, 91, 70], ⟨279, true, (154091/1000000)⟩⟩, ⟨.polynomial 53, [99, 14, 46, 97, 105, 18, 72], ⟨234, true, (70751/500000)⟩⟩, ⟨.polynomial 54, [51, 43, 94, 29, 20, 93, 76], ⟨157, true, (10273/100000)⟩⟩]
def state17 : List Endpoint := [⟨157, true, (10273/100000)⟩, ⟨234, true, (70751/500000)⟩, ⟨279, true, (154091/1000000)⟩, ⟨467, true, (25677/200000)⟩, ⟨456, true, (12063/62500)⟩, ⟨568, true, (56563/250000)⟩, ⟨137, true, (135467/1000000)⟩, ⟨356, true, (47981/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨157, true, (10273/100000)⟩, ⟨234, true, (70751/500000)⟩, ⟨279, true, (154091/1000000)⟩, ⟨467, true, (25677/200000)⟩, ⟨456, true, (12063/62500)⟩, ⟨568, true, (56563/250000)⟩, ⟨356, true, (47981/250000)⟩, ⟨168, true, (129711/1000000)⟩, ⟨149, true, (99169/1000000)⟩, ⟨358, true, (3057/31250)⟩, ⟨139, true, (122439/1000000)⟩, ⟨129, true, (101453/1000000)⟩, ⟨138, true, (63601/500000)⟩, ⟨38, true, (19559/200000)⟩, ⟨126, true, (37841/250000)⟩, ⟨569, true, (64089/200000)⟩, ⟨48, true, (164709/500000)⟩, ⟨14, true, (337363/1000000)⟩, ⟨37, true, (145381/500000)⟩, ⟨13, true, (339133/1000000)⟩, ⟨249, true, (43843/62500)⟩, ⟨124, true, (72263/100000)⟩, ⟨58, true, (694257/1000000)⟩, ⟨127, true, (104723/500000)⟩, ⟨167, true, (6139/50000)⟩, ⟨17, true, (151363/1000000)⟩, ⟨16, true, (141371/1000000)⟩, ⟨236, true, (63271/500000)⟩, ⟨36, true, (52381/500000)⟩, ⟨357, true, (19763/125000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (200513/500000)⟩, ⟨349, false, (25954358727/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26126745161043/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26008436677/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (165169768505741/251000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66487123/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (362712/784375)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 38, 40, 42, 43, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 22, [9, 68, 22, 57, 13, 51, 49], ⟨678, true, (94419/1000000)⟩⟩, ⟨.polynomial 55, [28, 15, 59], ⟨123, true, (185453/500000)⟩⟩, ⟨.polynomial 30, [67, 66, 6], ⟨245, true, (5922/15625)⟩⟩, ⟨.polynomial 31, [68, 65, 6], ⟨247, true, (62877/200000)⟩⟩, ⟨.polynomial 56, [67, 27, 4], ⟨125, true, (50647/125000)⟩⟩, ⟨.polynomial 32, [58, 8, 29], ⟨146, true, (68833/200000)⟩⟩, ⟨.polynomial 33, [22, 56], ⟨248, true, (117519/1000000)⟩⟩, ⟨.polynomial 35, [22, 50], ⟨59, true, (78709/500000)⟩⟩]
def state18 : List Endpoint := [⟨59, true, (78709/500000)⟩, ⟨248, true, (117519/1000000)⟩, ⟨146, true, (68833/200000)⟩, ⟨125, true, (50647/125000)⟩, ⟨247, true, (62877/200000)⟩, ⟨245, true, (5922/15625)⟩, ⟨123, true, (185453/500000)⟩, ⟨678, true, (94419/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 14, 79, 36, 24, 68, 63], ⟨468, true, (144767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 15, 80, 37, 78, 19, 61], ⟨169, true, (10237/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 39, 80, 28, 79, 20, 62], ⟨179, true, (96123/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [54, 62, 79, 81, 85, 17], ⟨357, true, (79153/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [54, 17, 79, 83, 86, 25], ⟨36, true, (52383/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [55, 18, 80, 84, 62, 22], ⟨356, false, (118339/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [55, 21, 81, 40, 90, 12, 80], ⟨236, true, (127323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [54, 73, 29, 0, 17, 71, 4], ⟨679, true, (10221/100000)⟩⟩]
def state19 : List Endpoint := [⟨679, true, (10221/100000)⟩, ⟨236, true, (127323/1000000)⟩, ⟨356, false, (118339/250000)⟩, ⟨36, true, (52383/500000)⟩, ⟨357, true, (79153/500000)⟩, ⟨179, true, (96123/1000000)⟩, ⟨169, true, (10237/100000)⟩, ⟨468, true, (144767/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [46, 73, 78, 1, 91, 35, 41], ⟨16, true, (28879/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [55, 21, 81, 82, 38, 12], ⟨126, true, (19001/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 12, 0, 83, 84, 78, 30], ⟨368, true, (24157/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [56, 72, 42, 15, 20, 80], ⟨347, true, (180877/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [57, 73, 43, 16, 40, 28], ⟨479, true, (110001/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [55, 0, 77, 1, 40, 38, 90], ⟨17, true, (76721/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 1, 78, 2, 80, 16, 12], ⟨167, true, (61703/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [55, 0, 26, 76, 77, 75, 38], ⟨579, true, (126921/1000000)⟩⟩]
def state20 : List Endpoint := [⟨579, true, (126921/1000000)⟩, ⟨167, true, (61703/500000)⟩, ⟨17, true, (76721/500000)⟩, ⟨479, true, (110001/1000000)⟩, ⟨347, true, (180877/1000000)⟩, ⟨368, true, (24157/250000)⟩, ⟨126, true, (19001/125000)⟩, ⟨16, true, (28879/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [55, 8, 3, 27, 45, 6, 35], ⟨127, true, (105731/500000)⟩⟩, ⟨.polynomial 37, [76, 24], ⟨58, true, (694269/1000000)⟩⟩, ⟨.polynomial 38, [88, 3], ⟨124, true, (90407/125000)⟩⟩, ⟨.polynomial 39, [89, 11], ⟨249, true, (35103/50000)⟩⟩, ⟨.polynomial 40, [15, 11, 86], ⟨13, true, (342161/1000000)⟩⟩, ⟨.polynomial 41, [16, 97, 86], ⟨37, true, (145383/500000)⟩⟩, ⟨.polynomial 42, [102, 8, 83], ⟨14, true, (169721/500000)⟩⟩, ⟨.polynomial 43, [104, 98, 22], ⟨48, true, (330767/1000000)⟩⟩]
def state21 : List Endpoint := [⟨48, true, (330767/1000000)⟩, ⟨14, true, (169721/500000)⟩, ⟨37, true, (145383/500000)⟩, ⟨13, true, (342161/1000000)⟩, ⟨249, true, (35103/50000)⟩, ⟨124, true, (90407/125000)⟩, ⟨58, true, (694269/1000000)⟩, ⟨127, true, (105731/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨48, true, (330767/1000000)⟩, ⟨14, true, (169721/500000)⟩, ⟨37, true, (145383/500000)⟩, ⟨13, true, (342161/1000000)⟩, ⟨249, true, (35103/50000)⟩, ⟨124, true, (90407/125000)⟩, ⟨58, true, (694269/1000000)⟩, ⟨127, true, (105731/500000)⟩, ⟨579, true, (126921/1000000)⟩, ⟨167, true, (61703/500000)⟩, ⟨17, true, (76721/500000)⟩, ⟨368, true, (24157/250000)⟩, ⟨16, true, (28879/200000)⟩, ⟨679, true, (10221/100000)⟩, ⟨236, true, (127323/1000000)⟩, ⟨356, false, (118339/250000)⟩, ⟨36, true, (52383/500000)⟩, ⟨357, true, (79153/500000)⟩, ⟨179, true, (96123/1000000)⟩, ⟨59, true, (78709/500000)⟩, ⟨248, true, (117519/1000000)⟩, ⟨247, true, (62877/200000)⟩, ⟨245, true, (5922/15625)⟩, ⟨157, true, (10273/100000)⟩, ⟨234, true, (70751/500000)⟩, ⟨279, true, (154091/1000000)⟩, ⟨467, true, (25677/200000)⟩, ⟨149, true, (99169/1000000)⟩, ⟨358, true, (3057/31250)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (200513/500000)⟩, ⟨349, false, (25954358727/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26126745161043/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26008436677/31500500000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (165169768505741/251000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66487123/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (362712/784375)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 24, 25, 28, 29, 32, 33, 34, 35, 40, 41, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 45, [62, 7, 23], ⟨125, true, (50899/125000)⟩⟩, ⟨.polynomial 46, [63, 26, 9], ⟨259, true, (93503/250000)⟩⟩, ⟨.polynomial 47, [54, 28, 11], ⟨146, true, (344791/1000000)⟩⟩, ⟨.polynomial 48, [26, 53, 12], ⟨156, true, (9973/31250)⟩⟩, ⟨.polynomial 49, [54, 12, 17], ⟨569, true, (322131/1000000)⟩⟩, ⟨.polynomial 50, [78, 73, 8, 24, 51], ⟨15, true, (143407/1000000)⟩⟩, ⟨.polynomial 4, [11, 69, 70, 5, 43], ⟨126, true, (38091/250000)⟩⟩, ⟨.polynomial 5, [71, 5, 11, 70, 44], ⟨269, true, (29007/200000)⟩⟩]
def state22 : List Endpoint := [⟨269, true, (29007/200000)⟩, ⟨126, true, (38091/250000)⟩, ⟨15, true, (143407/1000000)⟩, ⟨569, true, (322131/1000000)⟩, ⟨156, true, (9973/31250)⟩, ⟨146, true, (344791/1000000)⟩, ⟨259, true, (93503/250000)⟩, ⟨125, true, (50899/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 6, [83, 36, 81, 73, 47], ⟨38, true, (24449/250000)⟩⟩, ⟨.polynomial 8, [67, 20, 37, 66, 24], ⟨138, true, (25473/200000)⟩⟩, ⟨.polynomial 10, [84, 37, 78, 15, 55], ⟨129, true, (12697/125000)⟩⟩, ⟨.polynomial 11, [14, 62, 79, 69, 54], ⟨139, true, (61433/500000)⟩⟩, ⟨.polynomial 12, [3, 66, 18, 71, 56], ⟨358, true, (48913/500000)⟩⟩, ⟨.polynomial 13, [17, 64, 2, 66, 47], ⟨149, true, (19851/200000)⟩⟩, ⟨.polynomial 51, [71, 20, 25, 8, 4, 84, 62], ⟨168, true, (4063/31250)⟩⟩, ⟨.polynomial 14, [73, 81, 11, 6, 72, 21, 55], ⟨356, true, (48157/250000)⟩⟩]
def state23 : List Endpoint := [⟨356, true, (48157/250000)⟩, ⟨168, true, (4063/31250)⟩, ⟨149, true, (19851/200000)⟩, ⟨358, true, (48913/500000)⟩, ⟨139, true, (61433/500000)⟩, ⟨129, true, (12697/125000)⟩, ⟨138, true, (25473/200000)⟩, ⟨38, true, (24449/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 15, [34, 40, 71, 21, 4, 37, 51], ⟨137, true, (136329/1000000)⟩⟩, ⟨.polynomial 18, [87, 7, 83, 75, 23, 74, 64], ⟨568, true, (226323/1000000)⟩⟩, ⟨.polynomial 19, [40, 75, 81, 78, 82, 76, 56], ⟨456, true, (96609/500000)⟩⟩, ⟨.polynomial 20, [83, 2, 80, 79, 40, 76, 57], ⟨467, true, (128671/1000000)⟩⟩, ⟨.polynomial 52, [81, 6, 33, 25, 12, 72, 51], ⟨279, true, (154981/1000000)⟩⟩, ⟨.polynomial 53, [80, 14, 41, 78, 86, 18, 53], ⟨234, true, (71273/500000)⟩⟩, ⟨.polynomial 54, [44, 40, 75, 29, 20, 74, 57], ⟨157, true, (51843/500000)⟩⟩, ⟨.polynomial 22, [10, 90, 29, 79, 14, 73, 71], ⟨678, true, (94421/1000000)⟩⟩]
def state24 : List Endpoint := [⟨678, true, (94421/1000000)⟩, ⟨157, true, (51843/500000)⟩, ⟨234, true, (71273/500000)⟩, ⟨279, true, (154981/1000000)⟩, ⟨467, true, (128671/1000000)⟩, ⟨456, true, (96609/500000)⟩, ⟨568, true, (226323/1000000)⟩, ⟨137, true, (136329/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 55, [38, 17, 81], ⟨123, true, (372687/1000000)⟩⟩, ⟨.polynomial 30, [89, 88, 6], ⟨245, true, (189609/500000)⟩⟩, ⟨.polynomial 31, [90, 87, 6], ⟨247, true, (314671/1000000)⟩⟩, ⟨.polynomial 56, [89, 34, 4], ⟨125, true, (102037/250000)⟩⟩, ⟨.polynomial 32, [80, 8, 37], ⟨146, true, (345077/1000000)⟩⟩, ⟨.polynomial 33, [29, 78], ⟨248, true, (59/500)⟩⟩, ⟨.polynomial 35, [25, 72], ⟨59, true, (79123/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 15, 101, 47, 31, 90, 85], ⟨468, true, (72627/500000)⟩⟩]
def state25 : List Endpoint := [⟨468, true, (72627/500000)⟩, ⟨59, true, (79123/500000)⟩, ⟨248, true, (59/500)⟩, ⟨146, true, (345077/1000000)⟩, ⟨125, true, (102037/250000)⟩, ⟨247, true, (314671/1000000)⟩, ⟨245, true, (189609/500000)⟩, ⟨123, true, (372687/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 16, 102, 48, 100, 20, 83], ⟨169, true, (51253/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 50, 102, 35, 101, 21, 84], ⟨179, true, (12021/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [76, 84, 101, 103, 107, 18], ⟨357, true, (158431/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [76, 17, 101, 105, 83, 22], ⟨356, false, (94671/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [76, 21, 102, 48, 111, 11, 101], ⟨236, true, (127543/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 94, 30, 0, 16, 92, 3], ⟨679, true, (51173/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [67, 94, 99, 1, 112, 41, 48], ⟨16, true, (145343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [76, 20, 102, 103, 44, 11], ⟨126, true, (152493/1000000)⟩⟩]
def state26 : List Endpoint := [⟨126, true, (152493/1000000)⟩, ⟨16, true, (145343/1000000)⟩, ⟨679, true, (51173/500000)⟩, ⟨236, true, (127543/1000000)⟩, ⟨356, false, (94671/200000)⟩, ⟨357, true, (158431/1000000)⟩, ⟨179, true, (12021/125000)⟩, ⟨169, true, (51253/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨126, true, (152493/1000000)⟩, ⟨16, true, (145343/1000000)⟩, ⟨679, true, (51173/500000)⟩, ⟨236, true, (127543/1000000)⟩, ⟨356, false, (94671/200000)⟩, ⟨357, true, (158431/1000000)⟩, ⟨179, true, (12021/125000)⟩, ⟨169, true, (51253/500000)⟩, ⟨468, true, (72627/500000)⟩, ⟨59, true, (79123/500000)⟩, ⟨248, true, (59/500)⟩, ⟨146, true, (345077/1000000)⟩, ⟨247, true, (314671/1000000)⟩, ⟨245, true, (189609/500000)⟩, ⟨678, true, (94421/1000000)⟩, ⟨157, true, (51843/500000)⟩, ⟨234, true, (71273/500000)⟩, ⟨279, true, (154981/1000000)⟩, ⟨467, true, (128671/1000000)⟩, ⟨149, true, (19851/200000)⟩, ⟨358, true, (48913/500000)⟩, ⟨129, true, (12697/125000)⟩, ⟨138, true, (25473/200000)⟩, ⟨38, true, (24449/250000)⟩, ⟨569, true, (322131/1000000)⟩, ⟨14, true, (169721/500000)⟩, ⟨37, true, (145383/500000)⟩, ⟨13, true, (342161/1000000)⟩, ⟨249, true, (35103/50000)⟩, ⟨124, true, (90407/125000)⟩, ⟨127, true, (105731/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (200513/500000)⟩, ⟨349, false, (25954358727/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨56, false, (26126745161043/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26008436677/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (165169768505741/251000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66487123/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (362712/784375)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 26, 27, 29, 30, 31, 35, 41, 42, 43, 44, 45, 47, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [39, 11, 0, 63, 64, 58, 22], ⟨368, true, (48323/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [40, 52, 31, 13, 17, 60], ⟨347, true, (181139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [41, 53, 32, 14, 30, 21], ⟨479, true, (881/8000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [39, 0, 57, 1, 30, 28, 70], ⟨17, true, (77059/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [40, 1, 58, 2, 60, 15, 11], ⟨167, true, (61771/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [39, 0, 23, 56, 57, 55, 29], ⟨579, true, (31793/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [39, 8, 3, 24, 35, 6, 27], ⟨127, true, (339/1600)⟩⟩, ⟨.polynomial 37, [56, 21], ⟨58, true, (694271/1000000)⟩⟩]
def state27 : List Endpoint := [⟨58, true, (694271/1000000)⟩, ⟨127, true, (339/1600)⟩, ⟨579, true, (31793/250000)⟩, ⟨167, true, (61771/500000)⟩, ⟨17, true, (77059/500000)⟩, ⟨479, true, (881/8000)⟩, ⟨347, true, (181139/1000000)⟩, ⟨368, true, (48323/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 38, [68, 3], ⟨124, true, (11303/15625)⟩⟩, ⟨.polynomial 39, [69, 11], ⟨249, true, (175549/250000)⟩⟩, ⟨.polynomial 40, [41, 11, 66], ⟨13, true, (343109/1000000)⟩⟩, ⟨.polynomial 42, [81, 7, 62], ⟨14, true, (170059/500000)⟩⟩, ⟨.polynomial 43, [83, 77, 20], ⟨48, true, (165627/500000)⟩⟩, ⟨.polynomial 45, [74, 6, 28], ⟨125, true, (408561/1000000)⟩⟩, ⟨.polynomial 46, [75, 31, 8], ⟨259, true, (375153/1000000)⟩⟩, ⟨.polynomial 47, [66, 33, 10], ⟨146, true, (345213/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (345213/1000000)⟩, ⟨259, true, (375153/1000000)⟩, ⟨125, true, (408561/1000000)⟩, ⟨48, true, (165627/500000)⟩, ⟨14, true, (170059/500000)⟩, ⟨13, true, (343109/1000000)⟩, ⟨249, true, (175549/250000)⟩, ⟨124, true, (11303/15625)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 48, [31, 65, 11], ⟨156, true, (80057/250000)⟩⟩, ⟨.polynomial 49, [66, 11, 19], ⟨569, true, (161259/500000)⟩⟩, ⟨.polynomial 50, [90, 85, 7, 27, 64], ⟨15, true, (143931/1000000)⟩⟩, ⟨.polynomial 4, [10, 81, 82, 5, 59], ⟨126, true, (152567/1000000)⟩⟩, ⟨.polynomial 5, [83, 5, 10, 82, 60], ⟨269, true, (145207/1000000)⟩⟩, ⟨.polynomial 8, [78, 20, 41, 77, 25], ⟨138, true, (25477/200000)⟩⟩, ⟨.polynomial 10, [95, 41, 89, 13, 67], ⟨129, true, (101603/1000000)⟩⟩, ⟨.polynomial 11, [12, 73, 90, 80, 67], ⟨139, true, (122999/1000000)⟩⟩]
def state29 : List Endpoint := [⟨139, true, (122999/1000000)⟩, ⟨129, true, (101603/1000000)⟩, ⟨138, true, (25477/200000)⟩, ⟨269, true, (145207/1000000)⟩, ⟨126, true, (152567/1000000)⟩, ⟨15, true, (143931/1000000)⟩, ⟨569, true, (161259/500000)⟩, ⟨156, true, (80057/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 13, [14, 74, 1, 76, 61], ⟨149, true, (3971/40000)⟩⟩, ⟨.polynomial 51, [81, 17, 24, 6, 3, 94, 72], ⟨168, true, (32521/250000)⟩⟩, ⟨.polynomial 14, [83, 91, 9, 49, 82, 18, 68], ⟨356, true, (19277/100000)⟩⟩, ⟨.polynomial 15, [33, 43, 81, 18, 3, 39, 65], ⟨137, true, (136553/1000000)⟩⟩, ⟨.polynomial 19, [41, 84, 90, 87, 91, 85, 69], ⟨456, true, (6039/31250)⟩⟩, ⟨.polynomial 20, [92, 1, 89, 88, 41, 85, 70], ⟨467, true, (128743/1000000)⟩⟩, ⟨.polynomial 52, [90, 5, 32, 21, 9, 81, 64], ⟨279, true, (15519/100000)⟩⟩, ⟨.polynomial 53, [89, 11, 41, 87, 95, 15, 66], ⟨234, true, (71401/500000)⟩⟩]
def state30 : List Endpoint := [⟨234, true, (71401/500000)⟩, ⟨279, true, (15519/100000)⟩, ⟨467, true, (128743/1000000)⟩, ⟨456, true, (6039/31250)⟩, ⟨137, true, (136553/1000000)⟩, ⟨356, true, (19277/100000)⟩, ⟨168, true, (32521/250000)⟩, ⟨149, true, (3971/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨234, true, (71401/500000)⟩, ⟨279, true, (15519/100000)⟩, ⟨467, true, (128743/1000000)⟩, ⟨456, true, (6039/31250)⟩, ⟨356, true, (19277/100000)⟩, ⟨168, true, (32521/250000)⟩, ⟨149, true, (3971/40000)⟩, ⟨139, true, (122999/1000000)⟩, ⟨129, true, (101603/1000000)⟩, ⟨138, true, (25477/200000)⟩, ⟨126, true, (152567/1000000)⟩, ⟨569, true, (161259/500000)⟩, ⟨259, true, (375153/1000000)⟩, ⟨48, true, (165627/500000)⟩, ⟨14, true, (170059/500000)⟩, ⟨13, true, (343109/1000000)⟩, ⟨249, true, (175549/250000)⟩, ⟨124, true, (11303/15625)⟩, ⟨58, true, (694271/1000000)⟩, ⟨127, true, (339/1600)⟩, ⟨167, true, (61771/500000)⟩, ⟨17, true, (77059/500000)⟩, ⟨16, true, (145343/1000000)⟩, ⟨236, true, (127543/1000000)⟩, ⟨356, false, (94671/200000)⟩, ⟨357, true, (158431/1000000)⟩, ⟨179, true, (12021/125000)⟩, ⟨245, true, (189609/500000)⟩, ⟨358, true, (48913/500000)⟩, ⟨38, true, (24449/250000)⟩, ⟨37, true, (145383/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (200513/500000)⟩, ⟨349, false, (25954358727/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨56, false, (26126745161043/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26008436677/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (165169768505741/251000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66487123/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (362712/784375)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 33, 35, 36, 37, 38, 45, 52, 55, 58, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 54, [27, 26, 52, 19, 12, 51, 38], ⟨157, true, (103893/1000000)⟩⟩, ⟨.polynomial 55, [24, 11, 57], ⟨123, true, (37311/100000)⟩⟩, ⟨.polynomial 30, [65, 64, 5], ⟨245, true, (23703/62500)⟩⟩, ⟨.polynomial 31, [66, 63, 5], ⟨247, true, (314743/1000000)⟩⟩, ⟨.polynomial 56, [65, 23, 3], ⟨125, true, (6387/15625)⟩⟩, ⟨.polynomial 32, [56, 7, 25], ⟨146, true, (69057/200000)⟩⟩, ⟨.polynomial 33, [19, 54], ⟨248, true, (59087/500000)⟩⟩, ⟨.polynomial 35, [18, 50], ⟨59, true, (39609/250000)⟩⟩]
def state31 : List Endpoint := [⟨59, true, (39609/250000)⟩, ⟨248, true, (59087/500000)⟩, ⟨146, true, (69057/200000)⟩, ⟨125, true, (6387/15625)⟩, ⟨247, true, (314743/1000000)⟩, ⟨245, true, (23703/62500)⟩, ⟨123, true, (37311/100000)⟩, ⟨157, true, (103893/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 12, 77, 39, 21, 66, 61], ⟨468, true, (145399/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 13, 78, 40, 76, 16, 59], ⟨169, true, (102549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 35, 78, 40, 77, 17, 60], ⟨179, true, (96183/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [54, 60, 77, 79, 83, 15], ⟨357, true, (158457/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [54, 17, 77, 34, 86, 10, 76], ⟨236, true, (25519/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [54, 69, 23, 0, 14, 67, 2], ⟨679, true, (51189/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [46, 69, 74, 1, 87, 29, 35], ⟨16, true, (36411/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [55, 18, 77, 78, 32, 10], ⟨126, true, (30519/200000)⟩⟩]
def state32 : List Endpoint := [⟨126, true, (30519/200000)⟩, ⟨16, true, (36411/250000)⟩, ⟨679, true, (51189/500000)⟩, ⟨236, true, (25519/200000)⟩, ⟨357, true, (158457/1000000)⟩, ⟨179, true, (96183/1000000)⟩, ⟨169, true, (102549/1000000)⟩, ⟨468, true, (145399/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 10, 0, 79, 80, 74, 25], ⟨368, true, (12081/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [56, 68, 36, 13, 17, 76], ⟨347, true, (45301/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [57, 69, 37, 14, 34, 24], ⟨479, true, (22031/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [55, 0, 73, 1, 34, 33, 86], ⟨17, true, (15433/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 1, 74, 2, 76, 14, 10], ⟨167, true, (15447/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [55, 0, 23, 72, 73, 71, 32], ⟨579, true, (12723/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [55, 8, 3, 24, 39, 6, 30], ⟨127, true, (211967/1000000)⟩⟩, ⟨.polynomial 38, [83, 2], ⟨124, true, (361713/500000)⟩⟩]
def state33 : List Endpoint := [⟨124, true, (361713/500000)⟩, ⟨127, true, (211967/1000000)⟩, ⟨579, true, (12723/100000)⟩, ⟨167, true, (15447/125000)⟩, ⟨17, true, (15433/100000)⟩, ⟨479, true, (22031/200000)⟩, ⟨347, true, (45301/250000)⟩, ⟨368, true, (12081/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 39, [84, 10], ⟨249, true, (175557/250000)⟩⟩, ⟨.polynomial 40, [56, 10, 81], ⟨13, true, (34341/100000)⟩⟩, ⟨.polynomial 42, [96, 6, 77], ⟨14, true, (34033/100000)⟩⟩, ⟨.polynomial 43, [98, 92, 18], ⟨48, true, (331399/1000000)⟩⟩, ⟨.polynomial 45, [89, 5, 27], ⟨125, true, (20443/50000)⟩⟩, ⟨.polynomial 46, [90, 30, 7], ⟨259, true, (18771/50000)⟩⟩, ⟨.polynomial 47, [81, 32, 9], ⟨146, true, (345319/1000000)⟩⟩, ⟨.polynomial 48, [30, 80, 10], ⟨156, true, (320469/1000000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (320469/1000000)⟩, ⟨146, true, (345319/1000000)⟩, ⟨259, true, (18771/50000)⟩, ⟨125, true, (20443/50000)⟩, ⟨48, true, (331399/1000000)⟩, ⟨14, true, (34033/100000)⟩, ⟨13, true, (34341/100000)⟩, ⟨249, true, (175557/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨156, true, (320469/1000000)⟩, ⟨146, true, (345319/1000000)⟩, ⟨259, true, (18771/50000)⟩, ⟨125, true, (20443/50000)⟩, ⟨48, true, (331399/1000000)⟩, ⟨14, true, (34033/100000)⟩, ⟨13, true, (34341/100000)⟩, ⟨249, true, (175557/250000)⟩, ⟨124, true, (361713/500000)⟩, ⟨127, true, (211967/1000000)⟩, ⟨579, true, (12723/100000)⟩, ⟨167, true, (15447/125000)⟩, ⟨17, true, (15433/100000)⟩, ⟨368, true, (12081/125000)⟩, ⟨16, true, (36411/250000)⟩, ⟨679, true, (51189/500000)⟩, ⟨236, true, (25519/200000)⟩, ⟨357, true, (158457/1000000)⟩, ⟨179, true, (96183/1000000)⟩, ⟨59, true, (39609/250000)⟩, ⟨248, true, (59087/500000)⟩, ⟨247, true, (314743/1000000)⟩, ⟨245, true, (23703/62500)⟩, ⟨234, true, (71401/500000)⟩, ⟨149, true, (3971/40000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨356, false, (94671/200000)⟩, ⟨358, true, (48913/500000)⟩, ⟨38, true, (24449/250000)⟩, ⟨37, true, (145383/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (200513/500000)⟩, ⟨349, false, (25954358727/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨56, false, (26126745161043/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26008436677/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (165169768505741/251000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66487123/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (362712/784375)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 20, 21, 24, 25, 28, 29, 32, 38, 50, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 49, [48, 10, 15], ⟨569, true, (20163/62500)⟩⟩, ⟨.polynomial 50, [72, 67, 7, 20, 46], ⟨15, true, (36017/250000)⟩⟩, ⟨.polynomial 4, [10, 63, 64, 5, 41], ⟨126, true, (38153/250000)⟩⟩, ⟨.polynomial 5, [65, 5, 10, 64, 42], ⟨269, true, (4539/31250)⟩⟩, ⟨.polynomial 8, [60, 17, 31, 59, 30], ⟨138, true, (31847/250000)⟩⟩, ⟨.polynomial 10, [77, 29, 71, 13, 49], ⟨129, true, (10161/100000)⟩⟩, ⟨.polynomial 11, [12, 55, 72, 62, 49], ⟨139, true, (61521/500000)⟩⟩, ⟨.polynomial 13, [14, 56, 1, 58, 43], ⟨149, true, (1241/12500)⟩⟩]
def state35 : List Endpoint := [⟨149, true, (1241/12500)⟩, ⟨139, true, (61521/500000)⟩, ⟨129, true, (10161/100000)⟩, ⟨138, true, (31847/250000)⟩, ⟨269, true, (4539/31250)⟩, ⟨126, true, (38153/250000)⟩, ⟨15, true, (36017/250000)⟩, ⟨569, true, (20163/62500)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 51, [63, 33, 21, 6, 3, 76, 54], ⟨168, true, (1301/10000)⟩⟩, ⟨.polynomial 14, [65, 73, 9, 37, 64, 34, 50], ⟨356, true, (192801/1000000)⟩⟩, ⟨.polynomial 15, [28, 33, 63, 18, 3, 31, 47], ⟨137, true, (34153/250000)⟩⟩, ⟨.polynomial 19, [33, 66, 72, 69, 73, 67, 51], ⟨456, true, (48313/250000)⟩⟩, ⟨.polynomial 20, [74, 1, 71, 70, 33, 67, 52], ⟨467, true, (128761/1000000)⟩⟩, ⟨.polynomial 52, [72, 5, 28, 21, 9, 63, 46], ⟨279, true, (3881/25000)⟩⟩, ⟨.polynomial 53, [71, 11, 34, 69, 77, 15, 48], ⟨234, true, (142877/1000000)⟩⟩, ⟨.polynomial 54, [37, 33, 66, 24, 17, 65, 52], ⟨157, true, (103941/1000000)⟩⟩]
def state36 : List Endpoint := [⟨157, true, (103941/1000000)⟩, ⟨234, true, (142877/1000000)⟩, ⟨279, true, (3881/25000)⟩, ⟨467, true, (128761/1000000)⟩, ⟨456, true, (48313/250000)⟩, ⟨137, true, (34153/250000)⟩, ⟨356, true, (192801/1000000)⟩, ⟨168, true, (1301/10000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 55, [32, 13, 71], ⟨123, true, (373207/1000000)⟩⟩, ⟨.polynomial 30, [79, 78, 5], ⟨245, true, (94813/250000)⟩⟩, ⟨.polynomial 31, [80, 77, 5], ⟨247, true, (314761/1000000)⟩⟩, ⟨.polynomial 56, [79, 28, 3], ⟨125, true, (102227/250000)⟩⟩, ⟨.polynomial 32, [70, 7, 31], ⟨146, true, (345337/1000000)⟩⟩, ⟨.polynomial 33, [25, 68], ⟨248, true, (4729/40000)⟩⟩, ⟨.polynomial 35, [21, 64], ⟨59, true, (1981/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 13, 91, 53, 27, 80, 75], ⟨468, true, (909/6250)⟩⟩]
def state37 : List Endpoint := [⟨468, true, (909/6250)⟩, ⟨59, true, (1981/12500)⟩, ⟨248, true, (4729/40000)⟩, ⟨146, true, (345337/1000000)⟩, ⟨125, true, (102227/250000)⟩, ⟨247, true, (314761/1000000)⟩, ⟨245, true, (94813/250000)⟩, ⟨123, true, (373207/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 14, 92, 54, 90, 17, 73], ⟨169, true, (51281/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 42, 92, 54, 91, 18, 74], ⟨179, true, (96187/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [68, 74, 91, 93, 97, 16], ⟨357, true, (79231/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [68, 18, 91, 41, 100, 10, 90], ⟨236, true, (127607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 83, 25, 0, 14, 81, 2], ⟨679, true, (51193/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [60, 83, 88, 1, 101, 35, 41], ⟨16, true, (145739/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [69, 18, 91, 92, 38, 10], ⟨126, true, (76309/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [69, 81, 40, 12, 16, 89], ⟨347, true, (181221/1000000)⟩⟩]
def state38 : List Endpoint := [⟨347, true, (181221/1000000)⟩, ⟨126, true, (76309/500000)⟩, ⟨16, true, (145739/1000000)⟩, ⟨679, true, (51193/500000)⟩, ⟨236, true, (127607/1000000)⟩, ⟨357, true, (79231/500000)⟩, ⟨179, true, (96187/1000000)⟩, ⟨169, true, (51281/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [70, 82, 41, 13, 39, 24], ⟨479, true, (55081/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 0, 86, 1, 39, 38, 99], ⟨17, true, (154397/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [69, 1, 87, 2, 89, 13, 9], ⟨167, true, (24717/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [68, 0, 22, 85, 86, 84, 34], ⟨579, true, (127243/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [68, 7, 3, 23, 44, 5, 30], ⟨127, true, (21199/100000)⟩⟩, ⟨.polynomial 38, [96, 2], ⟨124, true, (144687/200000)⟩⟩, ⟨.polynomial 39, [97, 9], ⟨249, true, (175559/250000)⟩⟩, ⟨.polynomial 40, [69, 9, 94], ⟨13, true, (68701/200000)⟩⟩]
def state39 : List Endpoint := [⟨13, true, (68701/200000)⟩, ⟨249, true, (175559/250000)⟩, ⟨124, true, (144687/200000)⟩, ⟨127, true, (21199/100000)⟩, ⟨579, true, (127243/1000000)⟩, ⟨167, true, (24717/200000)⟩, ⟨17, true, (154397/1000000)⟩, ⟨479, true, (55081/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨13, true, (68701/200000)⟩, ⟨249, true, (175559/250000)⟩, ⟨124, true, (144687/200000)⟩, ⟨127, true, (21199/100000)⟩, ⟨579, true, (127243/1000000)⟩, ⟨167, true, (24717/200000)⟩, ⟨17, true, (154397/1000000)⟩, ⟨16, true, (145739/1000000)⟩, ⟨679, true, (51193/500000)⟩, ⟨236, true, (127607/1000000)⟩, ⟨357, true, (79231/500000)⟩, ⟨179, true, (96187/1000000)⟩, ⟨468, true, (909/6250)⟩, ⟨59, true, (1981/12500)⟩, ⟨248, true, (4729/40000)⟩, ⟨247, true, (314761/1000000)⟩, ⟨245, true, (94813/250000)⟩, ⟨157, true, (103941/1000000)⟩, ⟨234, true, (142877/1000000)⟩, ⟨279, true, (3881/25000)⟩, ⟨467, true, (128761/1000000)⟩, ⟨149, true, (1241/12500)⟩, ⟨138, true, (31847/250000)⟩, ⟨368, true, (12081/125000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨38, true, (24449/250000)⟩, ⟨37, true, (145383/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (200513/500000)⟩, ⟨349, false, (25954358727/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨56, false, (26126745161043/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26008436677/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (165169768505741/251000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66487123/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (362712/784375)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 24, 25, 26, 27, 32, 35, 53, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [66, 6, 47], ⟨14, true, (340397/1000000)⟩⟩, ⟨.polynomial 43, [68, 62, 13], ⟨48, true, (4143/12500)⟩⟩, ⟨.polynomial 45, [59, 5, 19], ⟨125, true, (408931/1000000)⟩⟩, ⟨.polynomial 46, [60, 22, 7], ⟨259, true, (375483/1000000)⟩⟩, ⟨.polynomial 47, [51, 24, 9], ⟨146, true, (172673/500000)⟩⟩, ⟨.polynomial 48, [22, 50, 10], ⟨156, true, (160263/500000)⟩⟩, ⟨.polynomial 49, [51, 10, 14], ⟨569, true, (322629/1000000)⟩⟩, ⟨.polynomial 50, [75, 70, 7, 20, 49], ⟨15, true, (28821/200000)⟩⟩]
def state40 : List Endpoint := [⟨15, true, (28821/200000)⟩, ⟨569, true, (322629/1000000)⟩, ⟨156, true, (160263/500000)⟩, ⟨146, true, (172673/500000)⟩, ⟨259, true, (375483/1000000)⟩, ⟨125, true, (408931/1000000)⟩, ⟨48, true, (4143/12500)⟩, ⟨14, true, (340397/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 4, [10, 66, 67, 5, 44], ⟨126, true, (152623/1000000)⟩⟩, ⟨.polynomial 5, [68, 5, 10, 67, 45], ⟨269, true, (145257/1000000)⟩⟩, ⟨.polynomial 10, [79, 31, 73, 12, 51], ⟨129, true, (101611/1000000)⟩⟩, ⟨.polynomial 11, [11, 57, 74, 64, 51], ⟨139, true, (24611/200000)⟩⟩, ⟨.polynomial 13, [13, 58, 1, 60, 45], ⟨149, true, (99281/1000000)⟩⟩, ⟨.polynomial 51, [65, 37, 36, 5, 35, 78, 56], ⟨168, true, (16263/125000)⟩⟩, ⟨.polynomial 14, [67, 75, 8, 39, 66, 38, 52], ⟨356, true, (24101/125000)⟩⟩, ⟨.polynomial 15, [26, 33, 65, 17, 3, 30, 49], ⟨137, true, (136629/1000000)⟩⟩]
def state41 : List Endpoint := [⟨137, true, (136629/1000000)⟩, ⟨356, true, (24101/125000)⟩, ⟨168, true, (16263/125000)⟩, ⟨149, true, (99281/1000000)⟩, ⟨139, true, (24611/200000)⟩, ⟨129, true, (101611/1000000)⟩, ⟨269, true, (145257/1000000)⟩, ⟨126, true, (152623/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 19, [32, 68, 74, 71, 75, 69, 53], ⟨456, true, (193253/1000000)⟩⟩, ⟨.polynomial 20, [76, 1, 73, 72, 32, 69, 54], ⟨467, true, (64383/500000)⟩⟩, ⟨.polynomial 52, [74, 5, 26, 20, 8, 65, 48], ⟨279, true, (38813/250000)⟩⟩, ⟨.polynomial 53, [73, 10, 33, 71, 79, 14, 50], ⟨234, true, (71449/500000)⟩⟩, ⟨.polynomial 54, [36, 31, 68, 23, 16, 67, 54], ⟨157, true, (6497/62500)⟩⟩, ⟨.polynomial 55, [30, 12, 73], ⟨123, true, (37323/100000)⟩⟩, ⟨.polynomial 30, [81, 80, 5], ⟨245, true, (379253/1000000)⟩⟩, ⟨.polynomial 31, [82, 79, 5], ⟨247, true, (157383/500000)⟩⟩]
def state42 : List Endpoint := [⟨247, true, (157383/500000)⟩, ⟨245, true, (379253/1000000)⟩, ⟨123, true, (37323/100000)⟩, ⟨157, true, (6497/62500)⟩, ⟨234, true, (71449/500000)⟩, ⟨279, true, (38813/250000)⟩, ⟨467, true, (64383/500000)⟩, ⟨456, true, (193253/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 56, [81, 27, 3], ⟨125, true, (204471/500000)⟩⟩, ⟨.polynomial 32, [72, 7, 30], ⟨146, true, (345351/1000000)⟩⟩, ⟨.polynomial 33, [24, 70], ⟨248, true, (739/6250)⟩⟩, ⟨.polynomial 35, [20, 66], ⟨59, true, (15849/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [71, 13, 93, 55, 26, 82, 77], ⟨468, true, (145451/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 14, 94, 56, 92, 17, 75], ⟨169, true, (51283/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 40, 94, 56, 93, 18, 76], ⟨179, true, (24047/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [70, 76, 93, 95, 99, 16], ⟨357, true, (2476/15625)⟩⟩]
def state43 : List Endpoint := [⟨357, true, (2476/15625)⟩, ⟨179, true, (24047/250000)⟩, ⟨169, true, (51283/500000)⟩, ⟨468, true, (145451/1000000)⟩, ⟨59, true, (15849/100000)⟩, ⟨248, true, (739/6250)⟩, ⟨146, true, (345351/1000000)⟩, ⟨125, true, (204471/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [70, 18, 93, 39, 102, 10, 92], ⟨236, true, (12761/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 85, 24, 0, 14, 83, 2], ⟨679, true, (25597/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [62, 85, 90, 1, 103, 34, 40], ⟨16, true, (145769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [71, 18, 93, 94, 37, 10], ⟨126, true, (9539/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [71, 83, 39, 12, 16, 91], ⟨347, true, (90613/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [72, 84, 40, 13, 38, 24], ⟨479, true, (27541/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [70, 0, 88, 1, 38, 37, 101], ⟨17, true, (77209/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 1, 89, 2, 91, 13, 9], ⟨167, true, (123587/1000000)⟩⟩]
def state44 : List Endpoint := [⟨167, true, (123587/1000000)⟩, ⟨17, true, (77209/500000)⟩, ⟨479, true, (27541/250000)⟩, ⟨347, true, (90613/500000)⟩, ⟨126, true, (9539/62500)⟩, ⟨16, true, (145769/1000000)⟩, ⟨679, true, (25597/250000)⟩, ⟨236, true, (12761/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨167, true, (123587/1000000)⟩, ⟨17, true, (77209/500000)⟩, ⟨479, true, (27541/250000)⟩, ⟨126, true, (9539/62500)⟩, ⟨16, true, (145769/1000000)⟩, ⟨679, true, (25597/250000)⟩, ⟨236, true, (12761/100000)⟩, ⟨357, true, (2476/15625)⟩, ⟨179, true, (24047/250000)⟩, ⟨468, true, (145451/1000000)⟩, ⟨59, true, (15849/100000)⟩, ⟨248, true, (739/6250)⟩, ⟨247, true, (157383/500000)⟩, ⟨245, true, (379253/1000000)⟩, ⟨157, true, (6497/62500)⟩, ⟨234, true, (71449/500000)⟩, ⟨279, true, (38813/250000)⟩, ⟨467, true, (64383/500000)⟩, ⟨456, true, (193253/1000000)⟩, ⟨149, true, (99281/1000000)⟩, ⟨129, true, (101611/1000000)⟩, ⟨569, true, (322629/1000000)⟩, ⟨124, true, (144687/200000)⟩, ⟨138, true, (31847/250000)⟩, ⟨368, true, (12081/125000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨38, true, (24449/250000)⟩, ⟨37, true, (145383/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨168, false, (200513/500000)⟩, ⟨349, false, (25954358727/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (26008436677/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (66487123/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (362712/784375)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 19, 20, 21, 22, 23, 27, 29, 33, 42, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [31, 0, 17, 44, 45, 43, 21], ⟨579, true, (63623/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [31, 6, 3, 18, 23, 4, 21], ⟨127, true, (42399/200000)⟩⟩, ⟨.polynomial 38, [55, 2], ⟨124, true, (723437/1000000)⟩⟩, ⟨.polynomial 39, [56, 8], ⟨249, true, (351119/500000)⟩⟩, ⟨.polynomial 40, [32, 8, 53], ⟨13, true, (68707/200000)⟩⟩, ⟨.polynomial 42, [67, 6, 49], ⟨14, true, (170209/500000)⟩⟩, ⟨.polynomial 43, [69, 64, 15], ⟨48, true, (331451/1000000)⟩⟩, ⟨.polynomial 45, [61, 5, 21], ⟨125, true, (408947/1000000)⟩⟩]
def state45 : List Endpoint := [⟨125, true, (408947/1000000)⟩, ⟨48, true, (331451/1000000)⟩, ⟨14, true, (170209/500000)⟩, ⟨13, true, (68707/200000)⟩, ⟨249, true, (351119/500000)⟩, ⟨124, true, (723437/1000000)⟩, ⟨127, true, (42399/200000)⟩, ⟨579, true, (63623/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 46, [62, 24, 7], ⟨259, true, (187749/500000)⟩⟩, ⟨.polynomial 47, [53, 26, 9], ⟨146, true, (345353/1000000)⟩⟩, ⟨.polynomial 48, [24, 52, 10], ⟨156, true, (320539/1000000)⟩⟩, ⟨.polynomial 49, [53, 10, 16], ⟨569, true, (161317/500000)⟩⟩, ⟨.polynomial 50, [76, 71, 7, 22, 52], ⟨15, true, (28823/200000)⟩⟩, ⟨.polynomial 4, [10, 68, 69, 5, 49], ⟨126, true, (1221/8000)⟩⟩, ⟨.polynomial 5, [70, 5, 10, 69, 50], ⟨269, true, (7263/50000)⟩⟩, ⟨.polynomial 11, [10, 58, 74, 65, 54], ⟨139, true, (123059/1000000)⟩⟩]
def state46 : List Endpoint := [⟨139, true, (123059/1000000)⟩, ⟨269, true, (7263/50000)⟩, ⟨126, true, (1221/8000)⟩, ⟨15, true, (28823/200000)⟩, ⟨569, true, (161317/500000)⟩, ⟨156, true, (320539/1000000)⟩, ⟨146, true, (345353/1000000)⟩, ⟨259, true, (187749/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 51, [65, 41, 40, 3, 39, 77, 57], ⟨168, true, (26021/200000)⟩⟩, ⟨.polynomial 14, [67, 75, 6, 43, 66, 42, 55], ⟨356, true, (19281/100000)⟩⟩, ⟨.polynomial 15, [26, 33, 65, 15, 2, 30, 52], ⟨137, true, (68317/500000)⟩⟩, ⟨.polynomial 20, [75, 0, 72, 71, 31, 68, 56], ⟨467, true, (128767/1000000)⟩⟩, ⟨.polynomial 52, [73, 39, 25, 17, 5, 64, 51], ⟨279, true, (31051/200000)⟩⟩, ⟨.polynomial 53, [72, 7, 32, 70, 78, 11, 53], ⟨234, true, (17863/125000)⟩⟩, ⟨.polynomial 54, [35, 30, 67, 20, 13, 66, 56], ⟨157, true, (20791/200000)⟩⟩, ⟨.polynomial 55, [29, 9, 72], ⟨123, true, (74647/200000)⟩⟩]
def state47 : List Endpoint := [⟨123, true, (74647/200000)⟩, ⟨157, true, (20791/200000)⟩, ⟨234, true, (17863/125000)⟩, ⟨279, true, (31051/200000)⟩, ⟨467, true, (128767/1000000)⟩, ⟨137, true, (68317/500000)⟩, ⟨356, true, (19281/100000)⟩, ⟨168, true, (26021/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨123, true, (74647/200000)⟩, ⟨157, true, (20791/200000)⟩, ⟨234, true, (17863/125000)⟩, ⟨279, true, (31051/200000)⟩, ⟨467, true, (128767/1000000)⟩, ⟨356, true, (19281/100000)⟩, ⟨168, true, (26021/200000)⟩, ⟨139, true, (123059/1000000)⟩, ⟨126, true, (1221/8000)⟩, ⟨569, true, (161317/500000)⟩, ⟨48, true, (331451/1000000)⟩, ⟨14, true, (170209/500000)⟩, ⟨13, true, (68707/200000)⟩, ⟨124, true, (723437/1000000)⟩, ⟨127, true, (42399/200000)⟩, ⟨167, true, (123587/1000000)⟩, ⟨17, true, (77209/500000)⟩, ⟨479, true, (27541/250000)⟩, ⟨16, true, (145769/1000000)⟩, ⟨357, true, (2476/15625)⟩, ⟨456, true, (193253/1000000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨37, true, (145383/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨146, false, (77947/125000)⟩, ⟨349, false, (25954358727/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (362712/784375)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 17, 18, 19, 21, 22, 24, 25, 26, 28, 31, 42, 49, 51, 52, 53, 55, 57, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 31, [45, 42, 4], ⟨247, true, (314767/1000000)⟩⟩, ⟨.polynomial 56, [44, 15, 2], ⟨125, true, (8179/20000)⟩⟩, ⟨.polynomial 32, [36, 6, 17], ⟨146, true, (172677/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [34, 8, 53, 26, 13, 43, 39], ⟨468, true, (72727/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [35, 9, 54, 27, 52, 11, 37], ⟨169, true, (12821/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [36, 24, 54, 27, 53, 12, 38], ⟨179, true, (96189/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [36, 12, 53, 24, 59, 6, 52], ⟨236, true, (127611/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [36, 46, 15, 0, 10, 44, 1], ⟨679, true, (102389/1000000)⟩⟩]
def state48 : List Endpoint := [⟨679, true, (102389/1000000)⟩, ⟨236, true, (127611/1000000)⟩, ⟨179, true, (96189/1000000)⟩, ⟨169, true, (12821/125000)⟩, ⟨468, true, (72727/500000)⟩, ⟨146, true, (172677/500000)⟩, ⟨125, true, (8179/20000)⟩, ⟨247, true, (314767/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [32, 46, 50, 1, 60, 20, 24], ⟨16, true, (72889/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [37, 29, 53, 54, 22, 7], ⟨126, true, (76313/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [37, 44, 24, 9, 12, 51], ⟨347, true, (181227/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [37, 28, 48, 0, 23, 22, 59], ⟨17, true, (19303/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 29, 49, 1, 51, 9, 7], ⟨167, true, (30897/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [38, 0, 17, 47, 48, 46, 22], ⟨579, true, (127247/1000000)⟩⟩, ⟨.polynomial 38, [56, 1], ⟨124, true, (361719/500000)⟩⟩, ⟨.polynomial 40, [38, 6, 54], ⟨13, true, (42943/125000)⟩⟩]
def state49 : List Endpoint := [⟨13, true, (42943/125000)⟩, ⟨124, true, (361719/500000)⟩, ⟨579, true, (127247/1000000)⟩, ⟨167, true, (30897/250000)⟩, ⟨17, true, (19303/125000)⟩, ⟨347, true, (181227/1000000)⟩, ⟨126, true, (76313/500000)⟩, ⟨16, true, (72889/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨13, true, (42943/125000)⟩, ⟨124, true, (361719/500000)⟩, ⟨579, true, (127247/1000000)⟩, ⟨17, true, (19303/125000)⟩, ⟨126, true, (76313/500000)⟩, ⟨679, true, (102389/1000000)⟩, ⟨236, true, (127611/1000000)⟩, ⟨468, true, (72727/500000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 4, 6, 8, 9, 12, 37, 39, 40, 48, 49, 54, 55, 58, 60, 63, 67, 68] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 43, [18, 17, 7], ⟨48, true, (165727/500000)⟩⟩, ⟨.polynomial 44, [7, 5, 15], ⟨123, true, (373237/1000000)⟩⟩, ⟨.polynomial 49, [13, 4, 7], ⟨569, true, (80659/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [13, 16, 18, 9, 22, 3, 6], ⟨16, true, (145781/1000000)⟩⟩, ⟨.polynomial 40, [13, 0, 18], ⟨13, true, (343547/1000000)⟩⟩]
def state50 : List Endpoint := [⟨13, true, (343547/1000000)⟩, ⟨16, true, (145781/1000000)⟩, ⟨569, true, (80659/250000)⟩, ⟨123, true, (373237/1000000)⟩, ⟨48, true, (165727/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-343547/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-165727/500000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-694271/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-373237/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-361719/500000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-80659/250000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-102389/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (343547/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((343547/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (165727/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((165727/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (694271/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((694271/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (373237/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((373237/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (361719/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((361719/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (80659/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((80659/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (102389/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((102389/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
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

def terminalBox : Box := [((31/251),(484539/1000000)), ((31/251),(55317/125000)), ((109867/200000),(220/251)), ((55523/125000),(220/251)), ((527289/1000000),(220/251)), ((37621/62500),(220/251)), ((303927/1000000),(110777/200000)), ((43301/200000),(466463/1000000)), ((36907/125000),(83581/125000)), ((115879/250000),(156699/200000)), ((732989/1000000),1), ((31/251),(469091/1000000)), ((31/251),(7261/15625)), ((764131/1000000),1)]

def box0 : Box := [((31/251),(484539/1000000)), ((31/251),(442599/1000000)), ((109867/200000),(220/251)), ((55523/125000),(220/251)), ((527289/1000000),(220/251)), ((120381/200000),(220/251)), ((303877/1000000),(110777/200000)), ((43301/200000),(466513/1000000)), ((294677/1000000),(83581/125000)), ((115879/250000),(156699/200000)), ((732989/1000000),1), ((31/251),(469241/1000000)), ((31/251),(7261/15625)), ((95513/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(484539/1000000)⟩, ⟨1,3,true,(55523/125000)⟩, ⟨2,10,true,(732989/1000000)⟩, ⟨3,2,true,(109867/200000)⟩, ⟨4,5,true,(120381/200000)⟩, ⟨5,13,true,(95513/125000)⟩, ⟨6,4,true,(527289/1000000)⟩, ⟨6,12,false,(7261/15625)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨7,8,true,(295243/1000000)⟩, ⟨8,1,false,(55317/125000)⟩, ⟨8,6,true,(303927/1000000)⟩, ⟨2,11,false,(469091/1000000)⟩, ⟨4,5,true,(37621/62500)⟩, ⟨5,13,true,(764131/1000000)⟩, ⟨9,7,false,(466463/1000000)⟩, ⟨7,8,true,(36907/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS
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
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  exact coordinate_bounds p hbox hs hstate50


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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmpmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpmpmp
