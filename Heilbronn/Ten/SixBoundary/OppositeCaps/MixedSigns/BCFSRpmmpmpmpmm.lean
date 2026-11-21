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

/-! The scalar contradiction of the BC/FS route Rpmmpmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpmpmm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,7,9) false, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) false] ++ base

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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨569, false, (29616111/50200000)⟩, ⟨369, false, (24660923927637/50200000000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (8351894585347/31375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (113688911/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,9) false (24660923927637/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((24660923927637/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (8351894585347/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-8351894585347/31375000000000))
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (-1,[36, 239]), (1,[39, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,2,3,7,9⟩
def clause : Clause := [[(-1,[236, 679]), (-1,[267, 369]), (1,[269, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,2,3,6,9⟩
def clause : Clause := [[(-1,[237, 679]), (-1,[267, 379]), (1,[279, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,2,3,1⟩
def clause : Clause := [[(-1,[29, 139]), (1,[39, 129]), (-1,[19, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,3,6,7⟩
def clause : Clause := [[(-1,[239, 679]), (-1,[269, 379]), (1,[279, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 5 6 8
def clause : Clause := [[(-1,[56, 389]), (1,[568, 39]), (-1,[68, 359]), (-1,[58, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 7 0 3 6 9
def clause : Clause := [[(-1,[36, 579]), (-1,[369, 57]), (1,[69, 357]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 2 3 9
def clause : Clause := [[(-1,[23, 679]), (1,[239, 67]), (-1,[39, 267]), (-1,[29, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportQuad (9,3,2,0) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨2,0,3,1,9⟩
def clause : Clause := [[(-1,[23, 129]), (-1,[12, 239]), (1,[29, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(-1,[236, 279]), (1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(-1,[36, 569]), (-1,[56, 369]), (1,[69, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 7 0 3 6 9
def clause : Clause := [[(-1,[36, 279]), (-1,[369, 27]), (1,[69, 237]), (-1,[39, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 6 0 2 5 7
def clause : Clause := [[(-1,[25, 367]), (-1,[257, 36]), (-1,[57, 236]), (1,[27, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (-1,[36, 359]), (1,[39, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(1,[36, 689]), (-1,[68, 369]), (-1,[69, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨7,0,2,3,6⟩
def clause : Clause := [[(-1,[27, 367]), (-1,[37, 267]), (1,[67, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨7,2,3,5,6⟩
def clause : Clause := [[(1,[237, 567]), (-1,[257, 367]), (-1,[267, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(-1,[357, 679]), (1,[367, 579]), (-1,[379, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (9,3,2,0) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 2) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 19], ⟨367, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [16, 54, 50], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [15, 56, 27], ⟨69, false, (3643/8000)⟩⟩, ⟨.polynomial 3, [9, 47, 28], ⟨269, false, (380989/1000000)⟩⟩, ⟨.polynomial 4, [62, 50, 61, 55, 18], ⟨29, true, (110897/1000000)⟩⟩, ⟨.polynomial 5, [60, 50, 57, 55, 16], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [0, 53, 57, 56, 21], ⟨69, true, (231863/1000000)⟩⟩, ⟨.polynomial 7, [65, 36, 62, 49, 15], ⟨38, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (243/2500)⟩, ⟨69, true, (231863/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨29, true, (110897/1000000)⟩, ⟨269, false, (380989/1000000)⟩, ⟨69, false, (3643/8000)⟩, ⟨357, false, (100899/200000)⟩, ⟨367, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 33, 2, 49, 21], ⟨236, true, (117957/1000000)⟩⟩, ⟨.polynomial 9, [51, 39, 50, 40, 18], ⟨389, true, (67651/500000)⟩⟩, ⟨.polynomial 10, [1, 26, 44, 35, 9], ⟨269, true, (26689/200000)⟩⟩, ⟨.polynomial 10, [2, 27, 45, 36, 7], ⟨367, true, (96897/1000000)⟩⟩, ⟨.polynomial 11, [65, 48, 61, 55, 10], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 12, [56, 29, 47, 37, 12], ⟨279, true, (25011/200000)⟩⟩, ⟨.polynomial 13, [6, 37, 62, 45, 26], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [10, 41, 61, 56, 28], ⟨129, true, (115403/1000000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (115403/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨279, true, (25011/200000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨367, true, (96897/1000000)⟩, ⟨269, true, (26689/200000)⟩, ⟨389, true, (67651/500000)⟩, ⟨236, true, (117957/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [57, 38, 51, 46, 20], ⟨359, true, (15837/100000)⟩⟩, ⟨.polynomial 16, [54, 41, 3, 47, 23], ⟨479, true, (129923/1000000)⟩⟩, ⟨.polynomial 17, [59, 34, 7, 42, 19], ⟨279, true, (39161/250000)⟩⟩, ⟨.polynomial 18, [0, 9, 52, 43, 25], ⟨789, true, (113861/1000000)⟩⟩, ⟨.polynomial 19, [57, 40, 4, 42, 23], ⟨149, true, (99967/1000000)⟩⟩, ⟨.polynomial 20, [63, 14, 11, 77, 62, 66, 23], ⟨36, true, (56297/500000)⟩⟩, ⟨.polynomial 21, [40, 14, 47, 70, 5, 67, 32], ⟨356, true, (268653/1000000)⟩⟩, ⟨.polynomial 22, [62, 50, 57, 55, 61, 51, 30], ⟨467, true, (116243/1000000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (116243/1000000)⟩, ⟨356, true, (268653/1000000)⟩, ⟨36, true, (56297/500000)⟩, ⟨149, true, (99967/1000000)⟩, ⟨789, true, (113861/1000000)⟩, ⟨279, true, (39161/250000)⟩, ⟨479, true, (129923/1000000)⟩, ⟨359, true, (15837/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [74, 14, 69, 7, 72, 49, 37], ⟨568, true, (297451/1000000)⟩⟩, ⟨.polynomial 24, [3, 42, 50, 74, 76, 44, 22], ⟨357, true, (221707/1000000)⟩⟩, ⟨.polynomial 25, [84, 42, 77, 60, 21, 14, 32], ⟨67, true, (111471/1000000)⟩⟩, ⟨.polynomial 26, [12, 0, 75, 15, 19, 46, 42], ⟨678, true, (99463/1000000)⟩⟩, ⟨.polynomial 27, [68, 44, 7, 62, 12, 4, 32], ⟨167, true, (24887/250000)⟩⟩, ⟨.polynomial 28, [16, 78, 65], ⟨25, true, (288863/1000000)⟩⟩, ⟨.polynomial 29, [8, 3, 18], ⟨37, true, (160481/500000)⟩⟩, ⟨.polynomial 30, [80, 4, 50], ⟨56, true, (297471/1000000)⟩⟩]
def state3 : List Endpoint := [⟨56, true, (297471/1000000)⟩, ⟨37, true, (160481/500000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨167, true, (24887/250000)⟩, ⟨678, true, (99463/1000000)⟩, ⟨67, true, (111471/1000000)⟩, ⟨357, true, (221707/1000000)⟩, ⟨568, true, (297451/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨56, true, (297471/1000000)⟩, ⟨37, true, (160481/500000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨167, true, (24887/250000)⟩, ⟨678, true, (99463/1000000)⟩, ⟨67, true, (111471/1000000)⟩, ⟨357, true, (221707/1000000)⟩, ⟨568, true, (297451/1000000)⟩, ⟨467, true, (116243/1000000)⟩, ⟨356, true, (268653/1000000)⟩, ⟨36, true, (56297/500000)⟩, ⟨149, true, (99967/1000000)⟩, ⟨789, true, (113861/1000000)⟩, ⟨279, true, (39161/250000)⟩, ⟨479, true, (129923/1000000)⟩, ⟨359, true, (15837/100000)⟩, ⟨129, true, (115403/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨367, true, (96897/1000000)⟩, ⟨389, true, (67651/500000)⟩, ⟨69, true, (231863/1000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨349, true, (8351894585347/31375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 25, 32, 34, 36, 37, 38, 39, 42, 43, 44, 45, 47, 48, 50, 51, 52, 53, 54, 55, 56, 62, 63, 66, 68, 71, 73, 74, 77, 80, 81, 83, 88, 89, 90] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [28, 47, 7], ⟨56, false, (121511/250000)⟩⟩, ⟨.polynomial 32, [48, 21, 28], ⟨689, false, (34477/62500)⟩⟩, ⟨.polynomial 33, [27, 15, 41], ⟨237, false, (100669/200000)⟩⟩, ⟨.polynomial 34, [21, 42, 35], ⟨369, true, (282897/1000000)⟩⟩, ⟨.polynomial 35, [12, 18, 36], ⟨469, true, (169583/500000)⟩⟩, ⟨.polynomial 36, [9, 37, 17], ⟨689, true, (76581/250000)⟩⟩, ⟨.polynomial 37, [56, 31], ⟨29, true, (5571/50000)⟩⟩, ⟨.polynomial 38, [40, 6], ⟨59, true, (73221/500000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (73221/500000)⟩, ⟨29, true, (5571/50000)⟩, ⟨689, true, (76581/250000)⟩, ⟨469, true, (169583/500000)⟩, ⟨369, true, (282897/1000000)⟩, ⟨237, false, (100669/200000)⟩, ⟨689, false, (34477/62500)⟩, ⟨56, false, (121511/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [41, 6], ⟨589, true, (64277/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [40, 18, 9, 19, 59, 1], ⟨69, true, (127173/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [41, 16, 59, 11, 41], ⟨357, false, (462533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [41, 7, 1, 21, 41], ⟨69, false, (107971/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [42, 8, 2, 22, 60, 29, 3], ⟨568, true, (76449/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [41, 0, 60, 13, 44, 30], ⟨356, false, (452859/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [42, 1, 61, 14, 44, 29, 33], ⟨369, false, (396063/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [43, 2, 62, 15, 42, 6], ⟨689, false, (472383/1000000)⟩⟩]
def state5 : List Endpoint := [⟨689, false, (472383/1000000)⟩, ⟨369, false, (396063/1000000)⟩, ⟨356, false, (452859/1000000)⟩, ⟨568, true, (76449/250000)⟩, ⟨69, false, (107971/250000)⟩, ⟨357, false, (462533/1000000)⟩, ⟨69, true, (127173/500000)⟩, ⟨589, true, (64277/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [43, 10, 6, 63, 69, 62, 61], ⟨236, true, (4899/31250)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [14, 35, 59, 0, 62, 30], ⟨269, true, (177013/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,9, false⟩, [43, 14, 0, 1, 43], ⟨269, false, (78331/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [42, 14, 1, 63, 65, 60, 38], ⟨368, true, (6093/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [43, 15, 2, 64, 44, 31], ⟨146, false, (4767/8000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,6, true⟩, [6, 53, 60, 39, 31, 9], ⟨67, false, (3166/15625)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [7, 54, 61, 40, 72, 12], ⟨79, true, (111341/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [8, 55, 62, 41, 68, 5], ⟨279, true, (204523/1000000)⟩⟩]
def state6 : List Endpoint := [⟨279, true, (204523/1000000)⟩, ⟨79, true, (111341/500000)⟩, ⟨67, false, (3166/15625)⟩, ⟨146, false, (4767/8000)⟩, ⟨368, true, (6093/62500)⟩, ⟨269, false, (78331/250000)⟩, ⟨269, true, (177013/1000000)⟩, ⟨236, true, (4899/31250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 27, 32, 60, 61, 59, 57], ⟨579, true, (122029/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [46, 57, 0, 59, 27, 76, 18], ⟨27, true, (63389/500000)⟩⟩, ⟨.polynomial 40, [31, 58], ⟨39, true, (711321/1000000)⟩⟩, ⟨.polynomial 41, [61, 31], ⟨58, true, (699313/1000000)⟩⟩, ⟨.polynomial 42, [2, 77, 71], ⟨25, true, (156389/500000)⟩⟩, ⟨.polynomial 43, [12, 71, 47], ⟨237, true, (69333/200000)⟩⟩, ⟨.polynomial 44, [55, 6, 69], ⟨237, false, (227733/500000)⟩⟩, ⟨.polynomial 45, [74, 7, 6], ⟨259, true, (13111/31250)⟩⟩]
def state7 : List Endpoint := [⟨259, true, (13111/31250)⟩, ⟨237, false, (227733/500000)⟩, ⟨237, true, (69333/200000)⟩, ⟨25, true, (156389/500000)⟩, ⟨58, true, (699313/1000000)⟩, ⟨39, true, (711321/1000000)⟩, ⟨27, true, (63389/500000)⟩, ⟨579, true, (122029/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨259, true, (13111/31250)⟩, ⟨237, false, (227733/500000)⟩, ⟨237, true, (69333/200000)⟩, ⟨25, true, (156389/500000)⟩, ⟨58, true, (699313/1000000)⟩, ⟨39, true, (711321/1000000)⟩, ⟨579, true, (122029/1000000)⟩, ⟨279, true, (204523/1000000)⟩, ⟨79, true, (111341/500000)⟩, ⟨67, false, (3166/15625)⟩, ⟨368, true, (6093/62500)⟩, ⟨269, false, (78331/250000)⟩, ⟨236, true, (4899/31250)⟩, ⟨689, false, (472383/1000000)⟩, ⟨369, false, (396063/1000000)⟩, ⟨356, false, (452859/1000000)⟩, ⟨69, false, (107971/250000)⟩, ⟨357, false, (462533/1000000)⟩, ⟨369, true, (282897/1000000)⟩, ⟨56, true, (297471/1000000)⟩, ⟨37, true, (160481/500000)⟩, ⟨36, true, (56297/500000)⟩, ⟨129, true, (115403/1000000)⟩, ⟨389, true, (67651/500000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨349, true, (8351894585347/31375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 20, 21, 28, 32, 33, 42, 48, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 66, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 81, 83, 84, 85] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 46, [34, 6, 33], ⟨569, true, (308029/1000000)⟩⟩, ⟨.polynomial 47, [49, 23, 48, 43, 28], ⟨29, true, (57027/500000)⟩⟩, ⟨.polynomial 48, [14, 9, 44, 42, 3], ⟨269, true, (2121/10000)⟩⟩, ⟨.polynomial 49, [51, 26, 8, 46, 29], ⟨38, true, (26141/250000)⟩⟩, ⟨.polynomial 50, [25, 3, 23, 22, 19], ⟨69, true, (65603/250000)⟩⟩, ⟨.polynomial 10, [17, 38, 45, 23, 16], ⟨367, true, (261/2000)⟩⟩, ⟨.polynomial 11, [26, 47, 51, 8, 23], ⟨27, true, (134237/1000000)⟩⟩, ⟨.polynomial 51, [52, 40, 15, 41, 16], ⟨579, true, (144891/1000000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (144891/1000000)⟩, ⟨27, true, (134237/1000000)⟩, ⟨367, true, (261/2000)⟩, ⟨69, true, (65603/250000)⟩, ⟨38, true, (26141/250000)⟩, ⟨269, true, (2121/10000)⟩, ⟨29, true, (57027/500000)⟩, ⟨569, true, (308029/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [4, 44, 12, 47, 38], ⟨358, true, (19857/200000)⟩⟩, ⟨.polynomial 15, [51, 44, 9, 47, 34], ⟨359, true, (6283/31250)⟩⟩, ⟨.polynomial 17, [52, 43, 7, 47, 24], ⟨279, true, (106381/500000)⟩⟩, ⟨.polynomial 20, [54, 6, 34, 57, 53, 55, 35], ⟨36, true, (23167/200000)⟩⟩, ⟨.polynomial 52, [0, 1, 30, 5, 17, 52, 13], ⟨69, true, (35341/125000)⟩⟩, ⟨.polynomial 53, [16, 7, 54, 1, 58, 25, 28], ⟨27, true, (29223/200000)⟩⟩, ⟨.polynomial 23, [33, 37, 58, 4, 18, 32, 45], ⟨568, true, (62071/200000)⟩⟩, ⟨.polynomial 24, [3, 7, 33, 60, 20, 49, 31], ⟨357, true, (252951/1000000)⟩⟩]
def state9 : List Endpoint := [⟨357, true, (252951/1000000)⟩, ⟨568, true, (62071/200000)⟩, ⟨27, true, (29223/200000)⟩, ⟨69, true, (35341/125000)⟩, ⟨36, true, (23167/200000)⟩, ⟨279, true, (106381/500000)⟩, ⟨359, true, (6283/31250)⟩, ⟨358, true, (19857/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨357, true, (252951/1000000)⟩, ⟨568, true, (62071/200000)⟩, ⟨27, true, (29223/200000)⟩, ⟨69, true, (35341/125000)⟩, ⟨36, true, (23167/200000)⟩, ⟨279, true, (106381/500000)⟩, ⟨358, true, (19857/200000)⟩, ⟨579, true, (144891/1000000)⟩, ⟨367, true, (261/2000)⟩, ⟨29, true, (57027/500000)⟩, ⟨39, true, (711321/1000000)⟩, ⟨368, true, (6093/62500)⟩, ⟨236, true, (4899/31250)⟩, ⟨689, false, (472383/1000000)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 10, 14, 21, 26, 28, 29, 42, 44, 45, 47, 48, 49, 50, 53, 56, 57, 58, 60, 61, 64] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [27, 19, 10, 22, 9, 8, 14], ⟨67, true, (59553/500000)⟩⟩, ⟨.polynomial 28, [3, 27, 24], ⟨25, true, (66423/200000)⟩⟩, ⟨.polynomial 29, [6, 1, 10], ⟨37, true, (365441/1000000)⟩⟩, ⟨.polynomial 30, [29, 2, 23], ⟨56, true, (152553/500000)⟩⟩, ⟨.polynomial 31, [0, 29, 5], ⟨58, true, (708461/1000000)⟩⟩, ⟨.polynomial 54, [17, 27, 13], ⟨237, true, (95067/250000)⟩⟩, ⟨.polynomial 33, [20, 11, 27], ⟨237, false, (447227/1000000)⟩⟩, ⟨.polynomial 33, [1, 21, 12], ⟨379, false, (159959/1000000)⟩⟩]
def state10 : List Endpoint := [⟨379, false, (159959/1000000)⟩, ⟨237, false, (447227/1000000)⟩, ⟨237, true, (95067/250000)⟩, ⟨58, true, (708461/1000000)⟩, ⟨56, true, (152553/500000)⟩, ⟨37, true, (365441/1000000)⟩, ⟨25, true, (66423/200000)⟩, ⟨67, true, (59553/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [8, 0, 15], ⟨359, true, (237883/1000000)⟩⟩, ⟨.polynomial 34, [17, 30, 28], ⟨369, true, (633/2000)⟩⟩, ⟨.polynomial 56, [30, 17, 29], ⟨569, true, (330891/1000000)⟩⟩, ⟨.polynomial 39, [0, 24], ⟨589, true, (178097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [30, 12, 38, 9, 39, 10], ⟨27, true, (74169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [31, 13, 39, 10, 31], ⟨357, false, (209027/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [31, 4, 17, 18, 31], ⟨69, false, (2469/6250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [32, 5, 18, 19, 10, 21, 3], ⟨568, true, (6867/20000)⟩⟩]
def state11 : List Endpoint := [⟨568, true, (6867/20000)⟩, ⟨69, false, (2469/6250)⟩, ⟨357, false, (209027/500000)⟩, ⟨27, true, (74169/500000)⟩, ⟨589, true, (178097/1000000)⟩, ⟨569, true, (330891/1000000)⟩, ⟨369, true, (633/2000)⟩, ⟨359, true, (237883/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [32, 0, 41, 12, 34, 22], ⟨356, false, (110957/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [33, 1, 42, 13, 32, 5], ⟨689, false, (114873/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,7, true⟩, [11, 26, 40, 30, 5, 15], ⟨67, true, (119277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [12, 27, 41, 31, 43, 24], ⟨269, true, (13681/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,3, true⟩, [34, 10, 0, 32, 34], ⟨236, false, (217593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,9, false⟩, [35, 11, 1, 33, 35], ⟨269, false, (279721/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,9, true⟩, [36, 12, 2, 34, 36], ⟨369, false, (15093/40000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,6, true⟩, [0, 42, 44, 31, 27, 8], ⟨67, false, (85879/500000)⟩⟩]
def state12 : List Endpoint := [⟨67, false, (85879/500000)⟩, ⟨369, false, (15093/40000)⟩, ⟨269, false, (279721/1000000)⟩, ⟨236, false, (217593/1000000)⟩, ⟨269, true, (13681/62500)⟩, ⟨67, true, (119277/1000000)⟩, ⟨689, false, (114873/250000)⟩, ⟨356, false, (110957/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 2,3, true⟩, [1, 43, 45, 32, 3, 38], ⟨237, false, (217719/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [2, 44, 46, 33, 49, 5], ⟨279, true, (225003/1000000)⟩⟩, ⟨.polynomial 0, [34, 46], ⟨35, true, (14607/20000)⟩⟩, ⟨.polynomial 40, [8, 46], ⟨39, true, (719127/1000000)⟩⟩, ⟨.polynomial 57, [32, 9, 36], ⟨37, true, (91403/250000)⟩⟩, ⟨.polynomial 58, [55, 10, 49], ⟨56, true, (305277/1000000)⟩⟩, ⟨.polynomial 59, [46, 0, 55], ⟨568, false, (239109/500000)⟩⟩, ⟨.polynomial 43, [6, 43, 53], ⟨367, false, (18567/100000)⟩⟩]
def state13 : List Endpoint := [⟨367, false, (18567/100000)⟩, ⟨568, false, (239109/500000)⟩, ⟨56, true, (305277/1000000)⟩, ⟨37, true, (91403/250000)⟩, ⟨39, true, (719127/1000000)⟩, ⟨35, true, (14607/20000)⟩, ⟨279, true, (225003/1000000)⟩, ⟨237, false, (217719/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 44, [46, 6, 53], ⟨237, false, (217493/500000)⟩⟩, ⟨.polynomial 60, [6, 23, 37, 24, 50], ⟨356, true, (19543/62500)⟩⟩, ⟨.polynomial 61, [4, 45, 59, 0, 3], ⟨36, true, (123041/1000000)⟩⟩, ⟨.polynomial 50, [0, 24, 5, 25, 18], ⟨69, true, (309429/1000000)⟩⟩, ⟨.polynomial 50, [1, 25, 6, 26, 21], ⟨356, true, (86911/250000)⟩⟩, ⟨.polynomial 62, [62, 27, 1, 48, 19], ⟨36, true, (32427/250000)⟩⟩, ⟨.polynomial 10, [50, 57, 60, 28, 16], ⟨367, true, (157349/1000000)⟩⟩, ⟨.polynomial 11, [10, 62, 65, 33, 25], ⟨27, true, (165927/1000000)⟩⟩]
def state14 : List Endpoint := [⟨27, true, (165927/1000000)⟩, ⟨367, true, (157349/1000000)⟩, ⟨36, true, (32427/250000)⟩, ⟨356, true, (86911/250000)⟩, ⟨69, true, (309429/1000000)⟩, ⟨36, true, (123041/1000000)⟩, ⟨356, true, (19543/62500)⟩, ⟨237, false, (217493/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨27, true, (165927/1000000)⟩, ⟨367, true, (157349/1000000)⟩, ⟨36, true, (32427/250000)⟩, ⟨356, true, (86911/250000)⟩, ⟨237, false, (217493/500000)⟩, ⟨367, false, (18567/100000)⟩, ⟨37, true, (91403/250000)⟩, ⟨39, true, (719127/1000000)⟩, ⟨67, false, (85879/500000)⟩, ⟨69, false, (2469/6250)⟩, ⟨369, true, (633/2000)⟩, ⟨237, true, (95067/250000)⟩, ⟨236, true, (4899/31250)⟩, ⟨239, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 7, 8, 11, 12, 16, 25, 30, 34, 52, 54, 57, 58, 59, 60, 61, 62, 63, 66] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 63, [0, 1, 6, 19, 4], ⟨67, true, (138189/1000000)⟩⟩, ⟨.polynomial 64, [7, 18, 22, 2, 9], ⟨357, true, (141581/500000)⟩⟩, ⟨.polynomial 65, [22, 3, 21, 0, 6], ⟨567, true, (94181/1000000)⟩⟩, ⟨.polynomial 12, [14, 19, 22, 21, 8], ⟨279, true, (118527/500000)⟩⟩, ⟨.polynomial 66, [2, 20, 22, 1, 9], ⟨579, true, (94503/500000)⟩⟩, ⟨.polynomial 24, [7, 0, 15, 26, 12, 2, 14], ⟨357, true, (154007/500000)⟩⟩, ⟨.polynomial 30, [27, 5, 3], ⟨56, true, (32537/100000)⟩⟩, ⟨.polynomial 54, [19, 26, 8], ⟨237, true, (407117/1000000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (407117/1000000)⟩, ⟨56, true, (32537/100000)⟩, ⟨357, true, (154007/500000)⟩, ⟨579, true, (94503/500000)⟩, ⟨279, true, (118527/500000)⟩, ⟨567, true, (94181/1000000)⟩, ⟨357, true, (141581/500000)⟩, ⟨67, true, (138189/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 33, [0, 21, 4], ⟨379, false, (54409/500000)⟩⟩, ⟨.polynomial 55, [3, 0, 4], ⟨359, true, (194101/500000)⟩⟩, ⟨.polynomial 34, [11, 28, 26], ⟨369, true, (343349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [26, 14, 4, 13, 25, 1], ⟨369, false, (5318/15625)⟩⟩]
def state16 : List Endpoint := [⟨369, false, (5318/15625)⟩, ⟨369, true, (343349/1000000)⟩, ⟨359, true, (194101/500000)⟩, ⟨379, false, (54409/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  exact false_of_endpoints (index := areaIndex (3,6,9))
    (l := 1) (u := 0) (low := (343349/1000000)) (high := (5318/15625))
    hstate16 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpmmpmpmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpmpmm
