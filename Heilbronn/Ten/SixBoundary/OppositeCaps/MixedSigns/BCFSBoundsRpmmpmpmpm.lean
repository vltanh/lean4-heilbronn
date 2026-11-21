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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmpmp

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpmpm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-13218290649179/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((22136963941/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((13182493051/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 4 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2344975037503/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((979459828521/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-251959268731/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((114605887/12500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-176952252377/2008000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-643775128521/12550000000000))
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

def seeds : List Endpoint := [⟨569, false, (29616111/50200000)⟩, ⟨469, false, (42039840971/63001000000)⟩, ⟨146, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (13115253176527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52137268767/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (3241284577/31500500000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (126989023/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56437127/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (40837928764869/125500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (42039840971/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((42039840971/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (13115253176527/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((13115253176527/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52137268767/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52137268767/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (3241284577/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-3241284577/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (126989023/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-126989023/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (56437127/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-56437127/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (40837928764869/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-40837928764869/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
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
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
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
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 67, 60], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [20, 67, 60], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [52, 48, 34], ⟨245, true, (4514/15625)⟩⟩, ⟨.polynomial 3, [72, 58, 68, 63, 15], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [77, 47, 75, 52, 9], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [55, 49, 53, 51, 11], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [80, 44, 75, 58, 15], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [76, 44, 3, 46, 25], ⟨356, true, (176933/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (176933/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨245, true, (4514/15625)⟩, ⟨357, false, (100899/200000)⟩, ⟨356, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [47, 42, 46, 45, 7], ⟨138, true, (13801/125000)⟩⟩, ⟨.polynomial 9, [78, 32, 68, 1, 22], ⟨357, true, (155011/1000000)⟩⟩, ⟨.polynomial 10, [81, 37, 67, 61, 26], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [79, 35, 68, 50, 25], ⟨139, true, (22121/200000)⟩⟩, ⟨.polynomial 12, [78, 57, 71, 65, 10], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 13, [6, 44, 71, 53, 28], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [62, 38, 3, 44, 17], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 15, [56, 70, 44, 8, 52, 76, 26], ⟨346, true, (63007/500000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (63007/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨139, true, (22121/200000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (155011/1000000)⟩, ⟨138, true, (13801/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [55, 71, 42, 9, 53, 74, 27], ⟨356, true, (23027/125000)⟩⟩, ⟨.polynomial 17, [85, 63, 54, 89, 13, 64, 26], ⟨16, true, (113531/1000000)⟩⟩, ⟨.polynomial 18, [81, 9, 73, 59, 79, 55, 36], ⟨468, true, (118239/1000000)⟩⟩, ⟨.polynomial 19, [79, 10, 74, 58, 77, 56, 37], ⟨568, true, (215757/1000000)⟩⟩, ⟨.polynomial 20, [17, 57, 66, 61, 70, 59, 28], ⟨456, true, (175367/1000000)⟩⟩, ⟨.polynomial 21, [71, 57, 63, 62, 70, 58, 29], ⟨467, true, (57893/500000)⟩⟩, ⟨.polynomial 22, [7, 76, 11, 6, 70, 59, 27], ⟨369, true, (97979/1000000)⟩⟩, ⟨.polynomial 23, [65, 8, 43, 74, 17, 51, 25], ⟨279, true, (130041/1000000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (130041/1000000)⟩, ⟨369, true, (97979/1000000)⟩, ⟨467, true, (57893/500000)⟩, ⟨456, true, (175367/1000000)⟩, ⟨568, true, (215757/1000000)⟩, ⟨468, true, (118239/1000000)⟩, ⟨16, true, (113531/1000000)⟩, ⟨356, true, (23027/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [10, 80, 82, 59, 17, 47, 43], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 25, [76, 45, 10, 67, 14, 3, 29], ⟨167, true, (19369/200000)⟩⟩, ⟨.polynomial 26, [77, 46, 54, 20, 75, 47, 27], ⟨127, true, (38471/250000)⟩⟩, ⟨.polynomial 27, [14, 86, 72], ⟨25, true, (288863/1000000)⟩⟩, ⟨.polynomial 28, [24, 10, 65], ⟨13, true, (30977/100000)⟩⟩, ⟨.polynomial 29, [25, 85, 64], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 30, [93, 85, 11], ⟨48, true, (304239/1000000)⟩⟩, ⟨.polynomial 31, [85, 77, 14], ⟨235, true, (46277/125000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (46277/125000)⟩, ⟨48, true, (304239/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨13, true, (30977/100000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨127, true, (38471/250000)⟩, ⟨167, true, (19369/200000)⟩, ⟨678, true, (47159/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [82, 78, 11], ⟨245, true, (361367/1000000)⟩⟩, ⟨.polynomial 33, [83, 75, 11], ⟨247, true, (150893/500000)⟩⟩, ⟨.polynomial 34, [79, 7, 59], ⟨125, true, (84971/250000)⟩⟩, ⟨.polynomial 35, [63, 13, 9], ⟨146, true, (305631/1000000)⟩⟩, ⟨.polynomial 36, [61, 59, 10], ⟨156, true, (56569/200000)⟩⟩, ⟨.polynomial 37, [59, 50], ⟨59, true, (68247/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 21, 98, 34, 7, 78, 69], ⟨468, true, (34349/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 29, 98, 9, 96, 27, 63], ⟨179, true, (94867/1000000)⟩⟩]
def state4 : List Endpoint := [⟨179, true, (94867/1000000)⟩, ⟨468, true, (34349/250000)⟩, ⟨59, true, (68247/500000)⟩, ⟨156, true, (56569/200000)⟩, ⟨146, true, (305631/1000000)⟩, ⟨125, true, (84971/250000)⟩, ⟨247, true, (150893/500000)⟩, ⟨245, true, (361367/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨179, true, (94867/1000000)⟩, ⟨468, true, (34349/250000)⟩, ⟨59, true, (68247/500000)⟩, ⟨156, true, (56569/200000)⟩, ⟨146, true, (305631/1000000)⟩, ⟨125, true, (84971/250000)⟩, ⟨247, true, (150893/500000)⟩, ⟨245, true, (361367/1000000)⟩, ⟨235, true, (46277/125000)⟩, ⟨13, true, (30977/100000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨127, true, (38471/250000)⟩, ⟨167, true, (19369/200000)⟩, ⟨678, true, (47159/500000)⟩, ⟨279, true, (130041/1000000)⟩, ⟨369, true, (97979/1000000)⟩, ⟨467, true, (57893/500000)⟩, ⟨456, true, (175367/1000000)⟩, ⟨568, true, (215757/1000000)⟩, ⟨356, true, (23027/125000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (13801/125000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (13115253176527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52137268767/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (126989023/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56437127/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 26, 29, 31, 33, 34, 35, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 68, 70, 71, 73, 75, 76, 77, 79, 80, 81, 82, 85, 86, 88, 90, 91, 92, 95, 96, 97, 99, 100, 102, 103, 104, 109, 110, 111, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [38, 47, 68, 70, 75, 19], ⟨357, true, (39077/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [38, 19, 68, 72, 76, 25], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [39, 20, 69, 73, 80, 10, 68], ⟨236, true, (122413/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [40, 21, 70, 74, 47, 24], ⟨356, false, (473389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [36, 19, 29, 1, 81, 13, 73], ⟨16, true, (130753/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [36, 22, 67, 69, 70, 10], ⟨126, true, (139349/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [37, 23, 68, 70, 36, 59], ⟨146, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [38, 24, 69, 71, 36, 58], ⟨469, false, (627687/1000000)⟩⟩]
def state5 : List Endpoint := [⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨126, true, (139349/1000000)⟩, ⟨16, true, (130753/1000000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨236, true, (122413/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨357, true, (39077/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [38, 12, 2, 72, 74, 66, 31], ⟨368, true, (94847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [39, 59, 20, 15, 44, 42], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [40, 60, 21, 16, 73, 30], ⟨479, true, (53641/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 23, 27, 61, 62, 59, 57], ⟨579, true, (6037/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [4, 57, 1, 28, 86, 7, 81], ⟨17, true, (12701/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [5, 58, 2, 29, 78, 7, 35], ⟨127, true, (192827/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [41, 59, 2, 61, 24, 90, 40], ⟨27, true, (125489/1000000)⟩⟩, ⟨.polynomial 38, [62, 28], ⟨58, true, (86771/125000)⟩⟩]
def state6 : List Endpoint := [⟨58, true, (86771/125000)⟩, ⟨27, true, (125489/1000000)⟩, ⟨127, true, (192827/1000000)⟩, ⟨17, true, (12701/100000)⟩, ⟨579, true, (6037/50000)⟩, ⟨479, true, (53641/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (94847/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [76, 28], ⟨124, true, (139339/200000)⟩⟩, ⟨.polynomial 40, [2, 87, 78], ⟨25, true, (311489/1000000)⟩⟩, ⟨.polynomial 41, [16, 13, 74], ⟨13, true, (328329/1000000)⟩⟩, ⟨.polynomial 42, [17, 87, 73], ⟨37, true, (18161/62500)⟩⟩, ⟨.polynomial 43, [92, 7, 70], ⟨14, true, (31301/100000)⟩⟩, ⟨.polynomial 44, [94, 88, 22], ⟨48, true, (80849/250000)⟩⟩, ⟨.polynomial 45, [83, 8, 71], ⟨125, true, (378827/1000000)⟩⟩, ⟨.polynomial 46, [84, 37, 11], ⟨259, true, (343781/1000000)⟩⟩]
def state7 : List Endpoint := [⟨259, true, (343781/1000000)⟩, ⟨125, true, (378827/1000000)⟩, ⟨48, true, (80849/250000)⟩, ⟨14, true, (31301/100000)⟩, ⟨37, true, (18161/62500)⟩, ⟨13, true, (328329/1000000)⟩, ⟨25, true, (311489/1000000)⟩, ⟨124, true, (139339/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨259, true, (343781/1000000)⟩, ⟨125, true, (378827/1000000)⟩, ⟨48, true, (80849/250000)⟩, ⟨14, true, (31301/100000)⟩, ⟨37, true, (18161/62500)⟩, ⟨13, true, (328329/1000000)⟩, ⟨25, true, (311489/1000000)⟩, ⟨124, true, (139339/200000)⟩, ⟨58, true, (86771/125000)⟩, ⟨127, true, (192827/1000000)⟩, ⟨17, true, (12701/100000)⟩, ⟨579, true, (6037/50000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (94847/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨236, true, (122413/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨357, true, (39077/250000)⟩, ⟨179, true, (94867/1000000)⟩, ⟨59, true, (68247/500000)⟩, ⟨156, true, (56569/200000)⟩, ⟨247, true, (150893/500000)⟩, ⟨245, true, (361367/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (13115253176527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52137268767/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (126989023/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56437127/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 20, 21, 22, 23, 24, 26, 27, 30, 31, 44, 45, 52, 53, 54, 55, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 47, [43, 11, 42], ⟨569, true, (15337/50000)⟩⟩, ⟨.polynomial 48, [68, 63, 6, 22, 40], ⟨15, true, (132143/1000000)⟩⟩, ⟨.polynomial 49, [9, 58, 60, 3, 32], ⟨126, true, (144961/1000000)⟩⟩, ⟨.polynomial 5, [61, 3, 60, 59, 33], ⟨269, true, (69937/500000)⟩⟩, ⟨.polynomial 6, [73, 30, 71, 63, 36], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 8, [56, 18, 31, 55, 21], ⟨138, true, (30141/250000)⟩⟩, ⟨.polynomial 10, [74, 31, 68, 13, 44], ⟨129, true, (24529/250000)⟩⟩, ⟨.polynomial 11, [12, 51, 69, 58, 43], ⟨139, true, (29389/250000)⟩⟩]
def state8 : List Endpoint := [⟨139, true, (29389/250000)⟩, ⟨129, true, (24529/250000)⟩, ⟨138, true, (30141/250000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨269, true, (69937/500000)⟩, ⟨126, true, (144961/1000000)⟩, ⟨15, true, (132143/1000000)⟩, ⟨569, true, (15337/50000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [3, 55, 16, 60, 45], ⟨358, true, (24453/250000)⟩⟩, ⟨.polynomial 14, [66, 53, 2, 55, 36], ⟨149, true, (12229/125000)⟩⟩, ⟨.polynomial 50, [60, 18, 23, 8, 4, 74, 51], ⟨168, true, (12633/100000)⟩⟩, ⟨.polynomial 16, [62, 71, 33, 6, 61, 19, 44], ⟨356, true, (23119/125000)⟩⟩, ⟨.polynomial 17, [17, 68, 62, 18, 30, 13, 44], ⟨16, true, (65817/500000)⟩⟩, ⟨.polynomial 19, [77, 7, 73, 64, 21, 63, 53], ⟨568, true, (110037/500000)⟩⟩, ⟨.polynomial 20, [38, 64, 70, 67, 72, 65, 45], ⟨456, true, (185579/1000000)⟩⟩, ⟨.polynomial 21, [73, 64, 69, 68, 38, 65, 46], ⟨467, true, (118997/1000000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (118997/1000000)⟩, ⟨456, true, (185579/1000000)⟩, ⟨568, true, (110037/500000)⟩, ⟨16, true, (65817/500000)⟩, ⟨356, true, (23119/125000)⟩, ⟨168, true, (12633/100000)⟩, ⟨149, true, (12229/125000)⟩, ⟨358, true, (24453/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 23, [70, 6, 58, 23, 12, 61, 31], ⟨279, true, (34839/250000)⟩⟩, ⟨.polynomial 51, [41, 37, 63, 26, 17, 62, 45], ⟨157, true, (6003/62500)⟩⟩, ⟨.polynomial 24, [9, 79, 26, 66, 13, 61, 59], ⟨678, true, (94407/1000000)⟩⟩, ⟨.polynomial 25, [26, 61, 9, 73, 12, 3, 47], ⟨167, true, (97623/1000000)⟩⟩, ⟨.polynomial 28, [38, 7, 70], ⟨13, true, (32921/100000)⟩⟩, ⟨.polynomial 52, [38, 18, 71], ⟨123, true, (180187/500000)⟩⟩, ⟨.polynomial 32, [80, 78, 7], ⟨245, true, (371579/1000000)⟩⟩, ⟨.polynomial 33, [81, 77, 7], ⟨247, true, (304997/1000000)⟩⟩]
def state10 : List Endpoint := [⟨247, true, (304997/1000000)⟩, ⟨245, true, (371579/1000000)⟩, ⟨123, true, (180187/500000)⟩, ⟨13, true, (32921/100000)⟩, ⟨167, true, (97623/1000000)⟩, ⟨678, true, (94407/1000000)⟩, ⟨157, true, (6003/62500)⟩, ⟨279, true, (34839/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 34, [79, 33, 6], ⟨125, true, (611/1600)⟩⟩, ⟨.polynomial 35, [70, 9, 5], ⟨146, true, (15481/50000)⟩⟩, ⟨.polynomial 36, [8, 69, 6], ⟨156, true, (286671/1000000)⟩⟩, ⟨.polynomial 37, [26, 62], ⟨59, true, (30013/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 16, 92, 46, 30, 80, 75], ⟨468, true, (8851/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 48, 92, 33, 91, 21, 73], ⟨179, true, (19121/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [65, 73, 91, 93, 97, 18], ⟨357, true, (156439/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [65, 17, 91, 95, 98, 26], ⟨36, true, (52381/500000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (52381/500000)⟩, ⟨357, true, (156439/1000000)⟩, ⟨179, true, (19121/200000)⟩, ⟨468, true, (8851/62500)⟩, ⟨59, true, (30013/200000)⟩, ⟨156, true, (286671/1000000)⟩, ⟨146, true, (15481/50000)⟩, ⟨125, true, (611/1600)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [66, 18, 92, 96, 73, 23], ⟨356, false, (5917/12500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [66, 22, 93, 20, 102, 11, 92], ⟨236, true, (63011/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [46, 82, 88, 0, 102, 13, 44], ⟨16, true, (11/80)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [65, 20, 91, 93, 42, 10], ⟨126, true, (36343/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 10, 0, 94, 95, 88, 30], ⟨368, true, (23981/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [66, 82, 46, 13, 94, 27], ⟨479, true, (107679/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [53, 18, 22, 83, 84, 82, 37], ⟨579, true, (124877/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [53, 81, 1, 23, 42, 4, 101], ⟨17, true, (133231/1000000)⟩⟩]
def state12 : List Endpoint := [⟨17, true, (133231/1000000)⟩, ⟨579, true, (124877/1000000)⟩, ⟨479, true, (107679/1000000)⟩, ⟨368, true, (23981/250000)⟩, ⟨126, true, (36343/250000)⟩, ⟨16, true, (11/80)⟩, ⟨236, true, (63011/500000)⟩, ⟨356, false, (5917/12500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨17, true, (133231/1000000)⟩, ⟨579, true, (124877/1000000)⟩, ⟨479, true, (107679/1000000)⟩, ⟨368, true, (23981/250000)⟩, ⟨126, true, (36343/250000)⟩, ⟨16, true, (11/80)⟩, ⟨236, true, (63011/500000)⟩, ⟨356, false, (5917/12500)⟩, ⟨36, true, (52381/500000)⟩, ⟨357, true, (156439/1000000)⟩, ⟨179, true, (19121/200000)⟩, ⟨468, true, (8851/62500)⟩, ⟨59, true, (30013/200000)⟩, ⟨156, true, (286671/1000000)⟩, ⟨247, true, (304997/1000000)⟩, ⟨245, true, (371579/1000000)⟩, ⟨167, true, (97623/1000000)⟩, ⟨678, true, (94407/1000000)⟩, ⟨157, true, (6003/62500)⟩, ⟨279, true, (34839/250000)⟩, ⟨467, true, (118997/1000000)⟩, ⟨149, true, (12229/125000)⟩, ⟨358, true, (24453/250000)⟩, ⟨129, true, (24529/250000)⟩, ⟨124, true, (139339/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (13115253176527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52137268767/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (126989023/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56437127/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 22, 23, 24, 30, 31, 33, 47, 52, 54, 55, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [26, 43, 2, 20, 24, 4, 23], ⟨127, true, (194909/1000000)⟩⟩, ⟨.polynomial 38, [45, 18], ⟨58, true, (694257/1000000)⟩⟩, ⟨.polynomial 39, [57, 18], ⟨124, true, (697473/1000000)⟩⟩, ⟨.polynomial 41, [11, 8, 54], ⟨13, true, (167631/500000)⟩⟩, ⟨.polynomial 42, [12, 66, 53], ⟨37, true, (145381/500000)⟩⟩, ⟨.polynomial 43, [71, 5, 51], ⟨14, true, (319231/1000000)⟩⟩, ⟨.polynomial 44, [73, 67, 17], ⟨48, true, (5119/15625)⟩⟩, ⟨.polynomial 45, [63, 6, 25], ⟨125, true, (383957/1000000)⟩⟩]
def state13 : List Endpoint := [⟨125, true, (383957/1000000)⟩, ⟨48, true, (5119/15625)⟩, ⟨14, true, (319231/1000000)⟩, ⟨37, true, (145381/500000)⟩, ⟨13, true, (167631/500000)⟩, ⟨124, true, (697473/1000000)⟩, ⟨58, true, (694257/1000000)⟩, ⟨127, true, (194909/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 46, [64, 27, 9], ⟨259, true, (357233/1000000)⟩⟩, ⟨.polynomial 47, [53, 10, 52], ⟨569, true, (310877/1000000)⟩⟩, ⟨.polynomial 48, [78, 73, 6, 22, 50], ⟨15, true, (4337/31250)⟩⟩, ⟨.polynomial 49, [8, 68, 70, 3, 42], ⟨126, true, (145757/1000000)⟩⟩, ⟨.polynomial 5, [71, 3, 70, 69, 43], ⟨269, true, (141687/1000000)⟩⟩, ⟨.polynomial 6, [83, 35, 81, 73, 46], ⟨38, true, (19559/200000)⟩⟩, ⟨.polynomial 8, [66, 17, 36, 65, 21], ⟨138, true, (121741/1000000)⟩⟩, ⟨.polynomial 10, [84, 36, 78, 12, 54], ⟨129, true, (49113/500000)⟩⟩]
def state14 : List Endpoint := [⟨129, true, (49113/500000)⟩, ⟨138, true, (121741/1000000)⟩, ⟨38, true, (19559/200000)⟩, ⟨269, true, (141687/1000000)⟩, ⟨126, true, (145757/1000000)⟩, ⟨15, true, (4337/31250)⟩, ⟨569, true, (310877/1000000)⟩, ⟨259, true, (357233/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 11, [12, 61, 79, 68, 53], ⟨139, true, (118533/1000000)⟩⟩, ⟨.polynomial 13, [3, 65, 15, 70, 55], ⟨358, true, (3057/31250)⟩⟩, ⟨.polynomial 14, [76, 63, 2, 65, 46], ⟨149, true, (48923/500000)⟩⟩, ⟨.polynomial 50, [70, 17, 22, 8, 4, 84, 61], ⟨168, true, (31901/250000)⟩⟩, ⟨.polynomial 16, [72, 81, 33, 6, 71, 18, 54], ⟨356, true, (23183/125000)⟩⟩, ⟨.polynomial 19, [86, 6, 82, 73, 19, 72, 62], ⟨568, true, (27573/125000)⟩⟩, ⟨.polynomial 20, [37, 73, 79, 76, 81, 74, 54], ⟨456, true, (93509/500000)⟩⟩, ⟨.polynomial 21, [82, 73, 78, 77, 37, 74, 55], ⟨467, true, (119449/1000000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (119449/1000000)⟩, ⟨456, true, (93509/500000)⟩, ⟨568, true, (27573/125000)⟩, ⟨356, true, (23183/125000)⟩, ⟨168, true, (31901/250000)⟩, ⟨149, true, (48923/500000)⟩, ⟨358, true, (3057/31250)⟩, ⟨139, true, (118533/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [79, 5, 67, 21, 11, 70, 51], ⟨279, true, (4367/31250)⟩⟩, ⟨.polynomial 51, [40, 35, 72, 24, 16, 71, 54], ⟨157, true, (19823/200000)⟩⟩, ⟨.polynomial 24, [8, 88, 24, 75, 12, 70, 68], ⟨678, true, (94419/1000000)⟩⟩, ⟨.polynomial 25, [24, 70, 8, 82, 11, 3, 56], ⟨167, true, (97773/1000000)⟩⟩, ⟨.polynomial 52, [34, 16, 79], ⟨123, true, (364779/1000000)⟩⟩, ⟨.polynomial 32, [88, 86, 6], ⟨245, true, (186509/500000)⟩⟩, ⟨.polynomial 33, [89, 85, 6], ⟨247, true, (305449/1000000)⟩⟩, ⟨.polynomial 34, [87, 30, 5], ⟨125, true, (24189/62500)⟩⟩]
def state16 : List Endpoint := [⟨125, true, (24189/62500)⟩, ⟨247, true, (305449/1000000)⟩, ⟨245, true, (186509/500000)⟩, ⟨123, true, (364779/1000000)⟩, ⟨167, true, (97773/1000000)⟩, ⟨678, true, (94419/1000000)⟩, ⟨157, true, (19823/200000)⟩, ⟨279, true, (4367/31250)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 35, [78, 8, 4], ⟨146, true, (155111/500000)⟩⟩, ⟨.polynomial 36, [7, 77, 5], ⟨156, true, (9059/31250)⟩⟩, ⟨.polynomial 37, [24, 70], ⟨59, true, (152089/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 14, 100, 43, 28, 88, 83], ⟨468, true, (35661/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 45, 100, 31, 99, 19, 81], ⟨179, true, (95709/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [73, 81, 99, 101, 105, 16], ⟨357, true, (15653/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [73, 16, 99, 103, 106, 24], ⟨36, true, (52383/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [74, 17, 100, 104, 81, 21], ⟨356, false, (118339/250000)⟩⟩]
def state17 : List Endpoint := [⟨356, false, (118339/250000)⟩, ⟨36, true, (52383/500000)⟩, ⟨357, true, (15653/100000)⟩, ⟨179, true, (95709/1000000)⟩, ⟨468, true, (35661/250000)⟩, ⟨59, true, (152089/1000000)⟩, ⟨156, true, (9059/31250)⟩, ⟨146, true, (155111/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨356, false, (118339/250000)⟩, ⟨36, true, (52383/500000)⟩, ⟨357, true, (15653/100000)⟩, ⟨179, true, (95709/1000000)⟩, ⟨468, true, (35661/250000)⟩, ⟨59, true, (152089/1000000)⟩, ⟨156, true, (9059/31250)⟩, ⟨146, true, (155111/500000)⟩, ⟨125, true, (24189/62500)⟩, ⟨247, true, (305449/1000000)⟩, ⟨245, true, (186509/500000)⟩, ⟨123, true, (364779/1000000)⟩, ⟨167, true, (97773/1000000)⟩, ⟨678, true, (94419/1000000)⟩, ⟨157, true, (19823/200000)⟩, ⟨279, true, (4367/31250)⟩, ⟨467, true, (119449/1000000)⟩, ⟨456, true, (93509/500000)⟩, ⟨168, true, (31901/250000)⟩, ⟨149, true, (48923/500000)⟩, ⟨358, true, (3057/31250)⟩, ⟨129, true, (49113/500000)⟩, ⟨138, true, (121741/1000000)⟩, ⟨569, true, (310877/1000000)⟩, ⟨14, true, (319231/1000000)⟩, ⟨13, true, (167631/500000)⟩, ⟨124, true, (697473/1000000)⟩, ⟨127, true, (194909/1000000)⟩, ⟨17, true, (133231/1000000)⟩, ⟨16, true, (11/80)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (13115253176527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52137268767/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (126989023/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56437127/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 30, 34, 36, 37, 39, 40, 45, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [39, 18, 66, 29, 75, 11, 65], ⟨236, true, (63283/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [31, 55, 61, 0, 75, 26, 29], ⟨16, true, (6991/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [38, 19, 64, 66, 28, 10], ⟨126, true, (146171/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [38, 10, 0, 67, 68, 61, 25], ⟨368, true, (96049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [39, 55, 31, 13, 67, 23], ⟨479, true, (53867/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [37, 17, 21, 56, 57, 55, 28], ⟨579, true, (62747/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [37, 54, 1, 22, 30, 4, 74], ⟨17, true, (26911/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [38, 55, 2, 23, 33, 4, 28], ⟨127, true, (195241/1000000)⟩⟩]
def state18 : List Endpoint := [⟨127, true, (195241/1000000)⟩, ⟨17, true, (26911/200000)⟩, ⟨579, true, (62747/500000)⟩, ⟨479, true, (53867/500000)⟩, ⟨368, true, (96049/1000000)⟩, ⟨126, true, (146171/1000000)⟩, ⟨16, true, (6991/50000)⟩, ⟨236, true, (63283/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 38, [57, 21], ⟨58, true, (694269/1000000)⟩⟩, ⟨.polynomial 39, [69, 21], ⟨124, true, (697623/1000000)⟩⟩, ⟨.polynomial 41, [11, 8, 66], ⟨13, true, (168793/500000)⟩⟩, ⟨.polynomial 42, [12, 78, 65], ⟨37, true, (145383/500000)⟩⟩, ⟨.polynomial 43, [83, 5, 63], ⟨14, true, (64111/200000)⟩⟩, ⟨.polynomial 44, [85, 79, 17], ⟨48, true, (82161/250000)⟩⟩, ⟨.polynomial 45, [75, 6, 28], ⟨125, true, (96839/250000)⟩⟩, ⟨.polynomial 46, [76, 30, 9], ⟨259, true, (179119/500000)⟩⟩]
def state19 : List Endpoint := [⟨259, true, (179119/500000)⟩, ⟨125, true, (96839/250000)⟩, ⟨48, true, (82161/250000)⟩, ⟨14, true, (64111/200000)⟩, ⟨37, true, (145383/500000)⟩, ⟨13, true, (168793/500000)⟩, ⟨124, true, (697623/1000000)⟩, ⟨58, true, (694269/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 47, [65, 10, 64], ⟨569, true, (155747/500000)⟩⟩, ⟨.polynomial 48, [90, 85, 6, 22, 62], ⟨15, true, (140031/1000000)⟩⟩, ⟨.polynomial 49, [8, 80, 82, 3, 54], ⟨126, true, (36559/250000)⟩⟩, ⟨.polynomial 5, [83, 3, 82, 81, 55], ⟨269, true, (141823/1000000)⟩⟩, ⟨.polynomial 6, [95, 40, 93, 85, 58], ⟨38, true, (24449/250000)⟩⟩, ⟨.polynomial 8, [78, 17, 41, 77, 21], ⟨138, true, (60939/500000)⟩⟩, ⟨.polynomial 10, [96, 41, 90, 12, 66], ⟨129, true, (49123/500000)⟩⟩, ⟨.polynomial 11, [12, 73, 91, 80, 65], ⟨139, true, (118861/1000000)⟩⟩]
def state20 : List Endpoint := [⟨139, true, (118861/1000000)⟩, ⟨129, true, (49123/500000)⟩, ⟨138, true, (60939/500000)⟩, ⟨38, true, (24449/250000)⟩, ⟨269, true, (141823/1000000)⟩, ⟨126, true, (36559/250000)⟩, ⟨15, true, (140031/1000000)⟩, ⟨569, true, (155747/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 13, [3, 77, 15, 82, 67], ⟨358, true, (48913/500000)⟩⟩, ⟨.polynomial 14, [88, 75, 2, 77, 58], ⟨149, true, (12231/125000)⟩⟩, ⟨.polynomial 50, [82, 17, 22, 8, 4, 96, 73], ⟨168, true, (25561/200000)⟩⟩, ⟨.polynomial 16, [84, 93, 33, 6, 83, 18, 66], ⟨356, true, (46471/250000)⟩⟩, ⟨.polynomial 19, [98, 6, 94, 85, 19, 84, 74], ⟨568, true, (220643/1000000)⟩⟩, ⟨.polynomial 20, [39, 85, 91, 88, 93, 86, 66], ⟨456, true, (187221/1000000)⟩⟩, ⟨.polynomial 21, [94, 85, 90, 89, 39, 86, 67], ⟨467, true, (119513/1000000)⟩⟩, ⟨.polynomial 23, [91, 5, 79, 21, 11, 82, 63], ⟨279, true, (139787/1000000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (139787/1000000)⟩, ⟨467, true, (119513/1000000)⟩, ⟨456, true, (187221/1000000)⟩, ⟨568, true, (220643/1000000)⟩, ⟨356, true, (46471/250000)⟩, ⟨168, true, (25561/200000)⟩, ⟨149, true, (12231/125000)⟩, ⟨358, true, (48913/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨279, true, (139787/1000000)⟩, ⟨467, true, (119513/1000000)⟩, ⟨456, true, (187221/1000000)⟩, ⟨568, true, (220643/1000000)⟩, ⟨356, true, (46471/250000)⟩, ⟨168, true, (25561/200000)⟩, ⟨149, true, (12231/125000)⟩, ⟨358, true, (48913/500000)⟩, ⟨139, true, (118861/1000000)⟩, ⟨129, true, (49123/500000)⟩, ⟨138, true, (60939/500000)⟩, ⟨38, true, (24449/250000)⟩, ⟨126, true, (36559/250000)⟩, ⟨569, true, (155747/500000)⟩, ⟨259, true, (179119/500000)⟩, ⟨48, true, (82161/250000)⟩, ⟨14, true, (64111/200000)⟩, ⟨37, true, (145383/500000)⟩, ⟨13, true, (168793/500000)⟩, ⟨124, true, (697623/1000000)⟩, ⟨58, true, (694269/1000000)⟩, ⟨127, true, (195241/1000000)⟩, ⟨17, true, (26911/200000)⟩, ⟨16, true, (6991/50000)⟩, ⟨236, true, (63283/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨357, true, (15653/100000)⟩, ⟨179, true, (95709/1000000)⟩, ⟨245, true, (186509/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (13115253176527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52137268767/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (126989023/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56437127/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 33, 34, 35, 42, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 51, [28, 27, 48, 21, 14, 47, 33], ⟨157, true, (49729/500000)⟩⟩, ⟨.polynomial 24, [8, 64, 21, 51, 12, 46, 44], ⟨678, true, (94421/1000000)⟩⟩, ⟨.polynomial 25, [21, 46, 8, 58, 11, 3, 35], ⟨167, true, (97799/1000000)⟩⟩, ⟨.polynomial 52, [27, 15, 55], ⟨123, true, (182901/500000)⟩⟩, ⟨.polynomial 32, [64, 62, 6], ⟨245, true, (373221/1000000)⟩⟩, ⟨.polynomial 33, [65, 61, 6], ⟨247, true, (305513/1000000)⟩⟩, ⟨.polynomial 34, [63, 27, 5], ⟨125, true, (387699/1000000)⟩⟩, ⟨.polynomial 35, [54, 8, 4], ⟨146, true, (38789/125000)⟩⟩]
def state22 : List Endpoint := [⟨146, true, (38789/125000)⟩, ⟨125, true, (387699/1000000)⟩, ⟨247, true, (305513/1000000)⟩, ⟨245, true, (373221/1000000)⟩, ⟨123, true, (182901/500000)⟩, ⟨167, true, (97799/1000000)⟩, ⟨678, true, (94421/1000000)⟩, ⟨157, true, (49729/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [7, 53, 5], ⟨156, true, (290257/1000000)⟩⟩, ⟨.polynomial 37, [22, 48], ⟨59, true, (152391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [53, 14, 76, 35, 25, 64, 59], ⟨468, true, (71487/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [54, 37, 76, 28, 75, 19, 57], ⟨179, true, (95743/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [51, 57, 75, 77, 81, 16], ⟨357, true, (39151/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [51, 16, 75, 79, 56, 20], ⟨356, false, (94671/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [51, 19, 76, 37, 85, 10, 75], ⟨236, true, (126693/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [44, 65, 71, 0, 85, 33, 37], ⟨16, true, (140479/1000000)⟩⟩]
def state23 : List Endpoint := [⟨16, true, (140479/1000000)⟩, ⟨236, true, (126693/1000000)⟩, ⟨356, false, (94671/200000)⟩, ⟨357, true, (39151/250000)⟩, ⟨179, true, (95743/1000000)⟩, ⟨468, true, (71487/500000)⟩, ⟨59, true, (152391/1000000)⟩, ⟨156, true, (290257/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [51, 18, 74, 76, 35, 9], ⟨126, true, (73141/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 9, 0, 77, 78, 71, 27], ⟨368, true, (1501/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [52, 65, 39, 12, 77, 24], ⟨479, true, (53871/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [50, 16, 20, 66, 67, 65, 32], ⟨579, true, (62793/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [50, 64, 1, 21, 36, 4, 84], ⟨17, true, (8429/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [51, 65, 2, 22, 40, 4, 30], ⟨127, true, (6103/31250)⟩⟩, ⟨.polynomial 38, [67, 20], ⟨58, true, (694271/1000000)⟩⟩, ⟨.polynomial 39, [79, 20], ⟨124, true, (697649/1000000)⟩⟩]
def state24 : List Endpoint := [⟨124, true, (697649/1000000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨127, true, (6103/31250)⟩, ⟨17, true, (8429/62500)⟩, ⟨579, true, (62793/500000)⟩, ⟨479, true, (53871/500000)⟩, ⟨368, true, (1501/15625)⟩, ⟨126, true, (73141/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 41, [49, 8, 76], ⟨13, true, (67649/200000)⟩⟩, ⟨.polynomial 43, [92, 4, 72], ⟨14, true, (10027/31250)⟩⟩, ⟨.polynomial 44, [94, 88, 15], ⟨48, true, (164487/500000)⟩⟩, ⟨.polynomial 45, [84, 5, 26], ⟨125, true, (193877/500000)⟩⟩, ⟨.polynomial 46, [85, 28, 8], ⟨259, true, (358373/1000000)⟩⟩, ⟨.polynomial 47, [74, 9, 73], ⟨569, true, (155793/500000)⟩⟩, ⟨.polynomial 48, [99, 94, 5, 20, 72], ⟨15, true, (35069/250000)⟩⟩, ⟨.polynomial 49, [7, 89, 91, 3, 66], ⟨126, true, (146293/1000000)⟩⟩]
def state25 : List Endpoint := [⟨126, true, (146293/1000000)⟩, ⟨15, true, (35069/250000)⟩, ⟨569, true, (155793/500000)⟩, ⟨259, true, (358373/1000000)⟩, ⟨125, true, (193877/500000)⟩, ⟨48, true, (164487/500000)⟩, ⟨14, true, (10027/31250)⟩, ⟨13, true, (67649/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨126, true, (146293/1000000)⟩, ⟨15, true, (35069/250000)⟩, ⟨569, true, (155793/500000)⟩, ⟨259, true, (358373/1000000)⟩, ⟨48, true, (164487/500000)⟩, ⟨14, true, (10027/31250)⟩, ⟨13, true, (67649/200000)⟩, ⟨124, true, (697649/1000000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨127, true, (6103/31250)⟩, ⟨17, true, (8429/62500)⟩, ⟨368, true, (1501/15625)⟩, ⟨16, true, (140479/1000000)⟩, ⟨236, true, (126693/1000000)⟩, ⟨356, false, (94671/200000)⟩, ⟨357, true, (39151/250000)⟩, ⟨179, true, (95743/1000000)⟩, ⟨156, true, (290257/1000000)⟩, ⟨247, true, (305513/1000000)⟩, ⟨245, true, (373221/1000000)⟩, ⟨149, true, (12231/125000)⟩, ⟨358, true, (48913/500000)⟩, ⟨38, true, (24449/250000)⟩, ⟨37, true, (145383/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨56, false, (13115253176527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52137268767/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (126989023/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56437127/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19, 20, 23, 26, 27, 38, 39, 43, 49, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 5, [55, 3, 54, 53, 31], ⟨269, true, (141841/1000000)⟩⟩, ⟨.polynomial 8, [49, 12, 22, 48, 15], ⟨138, true, (24379/200000)⟩⟩, ⟨.polynomial 10, [67, 22, 61, 9, 38], ⟨129, true, (393/4000)⟩⟩, ⟨.polynomial 11, [9, 44, 62, 51, 38], ⟨139, true, (59477/500000)⟩⟩, ⟨.polynomial 14, [58, 45, 1, 47, 32], ⟨149, true, (97849/1000000)⟩⟩, ⟨.polynomial 50, [52, 13, 16, 6, 3, 66, 43], ⟨168, true, (799/6250)⟩⟩, ⟨.polynomial 16, [54, 63, 23, 28, 53, 14, 39], ⟨356, true, (46483/250000)⟩⟩, ⟨.polynomial 20, [26, 54, 60, 57, 62, 55, 39], ⟨456, true, (749/4000)⟩⟩]
def state26 : List Endpoint := [⟨456, true, (749/4000)⟩, ⟨356, true, (46483/250000)⟩, ⟨168, true, (799/6250)⟩, ⟨149, true, (97849/1000000)⟩, ⟨139, true, (59477/500000)⟩, ⟨129, true, (393/4000)⟩, ⟨138, true, (24379/200000)⟩, ⟨269, true, (141841/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 21, [63, 54, 59, 58, 26, 55, 40], ⟨467, true, (59761/500000)⟩⟩, ⟨.polynomial 23, [60, 4, 48, 16, 8, 51, 36], ⟨279, true, (69897/500000)⟩⟩, ⟨.polynomial 51, [29, 26, 53, 19, 13, 52, 39], ⟨157, true, (19903/200000)⟩⟩, ⟨.polynomial 25, [18, 50, 6, 62, 8, 2, 40], ⟨167, true, (97803/1000000)⟩⟩, ⟨.polynomial 52, [25, 12, 59], ⟨123, true, (182993/500000)⟩⟩, ⟨.polynomial 32, [68, 66, 5], ⟨245, true, (1493/4000)⟩⟩, ⟨.polynomial 33, [69, 65, 5], ⟨247, true, (152761/500000)⟩⟩, ⟨.polynomial 34, [67, 24, 4], ⟨125, true, (387811/1000000)⟩⟩]
def state27 : List Endpoint := [⟨125, true, (387811/1000000)⟩, ⟨247, true, (152761/500000)⟩, ⟨245, true, (1493/4000)⟩, ⟨123, true, (182993/500000)⟩, ⟨167, true, (97803/1000000)⟩, ⟨157, true, (19903/200000)⟩, ⟨279, true, (69897/500000)⟩, ⟨467, true, (59761/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 35, [58, 7, 4], ⟨146, true, (12413/40000)⟩⟩, ⟨.polynomial 36, [6, 57, 5], ⟨156, true, (145159/500000)⟩⟩, ⟨.polynomial 37, [20, 52], ⟨59, true, (38109/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 12, 80, 43, 23, 68, 63], ⟨468, true, (143057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 35, 80, 43, 79, 16, 61], ⟨179, true, (95753/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [55, 61, 79, 81, 85, 14], ⟨357, true, (156613/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [55, 16, 79, 34, 88, 9, 78], ⟨236, true, (25343/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [48, 68, 74, 0, 88, 29, 33], ⟨16, true, (140651/1000000)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (140651/1000000)⟩, ⟨236, true, (25343/200000)⟩, ⟨357, true, (156613/1000000)⟩, ⟨179, true, (95753/1000000)⟩, ⟨468, true, (143057/1000000)⟩, ⟨59, true, (38109/250000)⟩, ⟨156, true, (145159/500000)⟩, ⟨146, true, (12413/40000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [55, 16, 77, 79, 31, 8], ⟨126, true, (146301/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 8, 0, 80, 81, 74, 23], ⟨368, true, (19213/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [56, 68, 35, 11, 80, 21], ⟨479, true, (3367/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [54, 15, 18, 69, 70, 68, 29], ⟨579, true, (125599/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [54, 67, 1, 19, 33, 4, 87], ⟨17, true, (6747/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [55, 68, 2, 20, 36, 4, 26], ⟨127, true, (97653/500000)⟩⟩, ⟨.polynomial 39, [81, 18], ⟨124, true, (697653/1000000)⟩⟩, ⟨.polynomial 41, [55, 7, 78], ⟨13, true, (338417/1000000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (338417/1000000)⟩, ⟨124, true, (697653/1000000)⟩, ⟨127, true, (97653/500000)⟩, ⟨17, true, (6747/50000)⟩, ⟨579, true, (125599/1000000)⟩, ⟨479, true, (3367/31250)⟩, ⟨368, true, (19213/200000)⟩, ⟨126, true, (146301/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨13, true, (338417/1000000)⟩, ⟨124, true, (697653/1000000)⟩, ⟨127, true, (97653/500000)⟩, ⟨17, true, (6747/50000)⟩, ⟨579, true, (125599/1000000)⟩, ⟨479, true, (3367/31250)⟩, ⟨368, true, (19213/200000)⟩, ⟨16, true, (140651/1000000)⟩, ⟨236, true, (25343/200000)⟩, ⟨357, true, (156613/1000000)⟩, ⟨179, true, (95753/1000000)⟩, ⟨468, true, (143057/1000000)⟩, ⟨59, true, (38109/250000)⟩, ⟨156, true, (145159/500000)⟩, ⟨247, true, (152761/500000)⟩, ⟨245, true, (1493/4000)⟩, ⟨157, true, (19903/200000)⟩, ⟨279, true, (69897/500000)⟩, ⟨149, true, (97849/1000000)⟩, ⟨129, true, (393/4000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨356, false, (94671/200000)⟩, ⟨358, true, (48913/500000)⟩, ⟨38, true, (24449/250000)⟩, ⟨37, true, (145383/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨56, false, (13115253176527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52137268767/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (126989023/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56437127/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 22, 27, 29, 40, 46, 53, 54, 55, 56, 57, 58, 59, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 43, [59, 3, 40], ⟨14, true, (16047/50000)⟩⟩, ⟨.polynomial 44, [61, 56, 12], ⟨48, true, (329057/1000000)⟩⟩, ⟨.polynomial 45, [52, 4, 18], ⟨125, true, (387821/1000000)⟩⟩, ⟨.polynomial 46, [53, 20, 7], ⟨259, true, (358393/1000000)⟩⟩, ⟨.polynomial 47, [42, 8, 41], ⟨569, true, (311599/1000000)⟩⟩, ⟨.polynomial 48, [66, 61, 5, 17, 40], ⟨15, true, (70163/500000)⟩⟩, ⟨.polynomial 49, [7, 57, 59, 3, 36], ⟨126, true, (146303/1000000)⟩⟩, ⟨.polynomial 5, [60, 3, 59, 58, 37], ⟨269, true, (35461/250000)⟩⟩]
def state30 : List Endpoint := [⟨269, true, (35461/250000)⟩, ⟨126, true, (146303/1000000)⟩, ⟨15, true, (70163/500000)⟩, ⟨569, true, (311599/1000000)⟩, ⟨259, true, (358393/1000000)⟩, ⟨125, true, (387821/1000000)⟩, ⟨48, true, (329057/1000000)⟩, ⟨14, true, (16047/50000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 8, [54, 14, 30, 53, 29], ⟨138, true, (15237/125000)⟩⟩, ⟨.polynomial 11, [9, 48, 65, 55, 43], ⟨139, true, (59489/500000)⟩⟩, ⟨.polynomial 50, [55, 30, 16, 4, 1, 68, 46], ⟨168, true, (63923/500000)⟩⟩, ⟨.polynomial 16, [57, 66, 24, 34, 56, 31, 43], ⟨356, true, (9297/50000)⟩⟩, ⟨.polynomial 20, [27, 57, 63, 60, 65, 58, 43], ⟨456, true, (93627/500000)⟩⟩, ⟨.polynomial 21, [66, 57, 62, 61, 27, 58, 44], ⟨467, true, (119523/1000000)⟩⟩, ⟨.polynomial 23, [63, 32, 51, 15, 6, 54, 42], ⟨279, true, (27959/200000)⟩⟩, ⟨.polynomial 51, [30, 25, 56, 17, 11, 55, 44], ⟨157, true, (3981/40000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (3981/40000)⟩, ⟨279, true, (27959/200000)⟩, ⟨467, true, (119523/1000000)⟩, ⟨456, true, (93627/500000)⟩, ⟨356, true, (9297/50000)⟩, ⟨168, true, (63923/500000)⟩, ⟨139, true, (59489/500000)⟩, ⟨138, true, (15237/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 25, [17, 53, 34, 65, 35, 2, 45], ⟨167, true, (24451/250000)⟩⟩, ⟨.polynomial 52, [25, 10, 62], ⟨123, true, (183009/500000)⟩⟩, ⟨.polynomial 32, [71, 69, 5], ⟨245, true, (186627/500000)⟩⟩, ⟨.polynomial 34, [69, 21, 3], ⟨125, true, (387831/1000000)⟩⟩, ⟨.polynomial 36, [4, 58, 3], ⟨156, true, (290329/1000000)⟩⟩, ⟨.polynomial 37, [16, 54], ⟨59, true, (76221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [58, 10, 80, 47, 20, 69, 64], ⟨468, true, (143077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 32, 80, 47, 79, 13, 62], ⟨179, true, (23939/250000)⟩⟩]
def state32 : List Endpoint := [⟨179, true, (23939/250000)⟩, ⟨468, true, (143077/1000000)⟩, ⟨59, true, (76221/500000)⟩, ⟨156, true, (290329/1000000)⟩, ⟨125, true, (387831/1000000)⟩, ⟨245, true, (186627/500000)⟩, ⟨123, true, (183009/500000)⟩, ⟨167, true, (24451/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [56, 13, 79, 31, 87, 6, 78], ⟨236, true, (126719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [51, 68, 74, 0, 87, 25, 28], ⟨16, true, (28139/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [56, 13, 77, 79, 27, 6], ⟨126, true, (2286/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [55, 10, 13, 67, 68, 66, 22], ⟨579, true, (125601/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [55, 65, 33, 14, 27, 2, 84], ⟨17, true, (134959/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [56, 66, 34, 15, 30, 2, 48], ⟨127, true, (195307/1000000)⟩⟩, ⟨.polynomial 39, [79, 13], ⟨124, true, (348827/500000)⟩⟩, ⟨.polynomial 41, [56, 5, 76], ⟨13, true, (338461/1000000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (338461/1000000)⟩, ⟨124, true, (348827/500000)⟩, ⟨127, true, (195307/1000000)⟩, ⟨17, true, (134959/1000000)⟩, ⟨579, true, (125601/1000000)⟩, ⟨126, true, (2286/15625)⟩, ⟨16, true, (28139/200000)⟩, ⟨236, true, (126719/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨13, true, (338461/1000000)⟩, ⟨124, true, (348827/500000)⟩, ⟨127, true, (195307/1000000)⟩, ⟨17, true, (134959/1000000)⟩, ⟨579, true, (125601/1000000)⟩, ⟨126, true, (2286/15625)⟩, ⟨16, true, (28139/200000)⟩, ⟨236, true, (126719/1000000)⟩, ⟨179, true, (23939/250000)⟩, ⟨468, true, (143077/1000000)⟩, ⟨59, true, (76221/500000)⟩, ⟨156, true, (290329/1000000)⟩, ⟨245, true, (186627/500000)⟩, ⟨167, true, (24451/250000)⟩, ⟨279, true, (27959/200000)⟩, ⟨467, true, (119523/1000000)⟩, ⟨138, true, (15237/125000)⟩, ⟨479, true, (3367/31250)⟩, ⟨368, true, (19213/200000)⟩, ⟨129, true, (393/4000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨38, true, (24449/250000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨39, false, (52137268767/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (126989023/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 23, 37, 38, 51, 52, 55, 57, 58, 59, 60, 61, 62, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 43, [50, 3, 34], ⟨14, true, (320959/1000000)⟩⟩, ⟨.polynomial 44, [52, 48, 10], ⟨48, true, (329077/1000000)⟩⟩, ⟨.polynomial 53, [9, 7, 40], ⟨123, true, (366023/1000000)⟩⟩, ⟨.polynomial 46, [45, 17, 7], ⟨259, true, (89599/250000)⟩⟩, ⟨.polynomial 47, [36, 8, 35], ⟨569, true, (311601/1000000)⟩⟩, ⟨.polynomial 48, [57, 53, 5, 15, 34], ⟨15, true, (140337/1000000)⟩⟩, ⟨.polynomial 50, [44, 26, 24, 0, 22, 55, 36], ⟨168, true, (127847/1000000)⟩⟩, ⟨.polynomial 16, [46, 54, 18, 28, 45, 27, 35], ⟨356, true, (185941/1000000)⟩⟩]
def state34 : List Endpoint := [⟨356, true, (185941/1000000)⟩, ⟨168, true, (127847/1000000)⟩, ⟨15, true, (140337/1000000)⟩, ⟨569, true, (311601/1000000)⟩, ⟨259, true, (89599/250000)⟩, ⟨123, true, (366023/1000000)⟩, ⟨48, true, (329077/1000000)⟩, ⟨14, true, (320959/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 51, [20, 16, 43, 10, 4, 42, 34], ⟨157, true, (99527/1000000)⟩⟩, ⟨.polynomial 36, [0, 41, 22], ⟨156, true, (290331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [40, 2, 59, 32, 8, 50, 46], ⟨468, true, (143081/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [39, 4, 58, 17, 65, 8, 57], ⟨236, true, (396/3125)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [35, 49, 53, 0, 65, 12, 15], ⟨16, true, (70353/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [38, 26, 28, 47, 48, 46, 8], ⟨579, true, (62801/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [38, 45, 31, 29, 13, 1, 62], ⟨17, true, (134963/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [39, 46, 32, 30, 16, 20, 34], ⟨127, true, (48827/250000)⟩⟩]
def state35 : List Endpoint := [⟨127, true, (48827/250000)⟩, ⟨17, true, (134963/1000000)⟩, ⟨579, true, (62801/500000)⟩, ⟨16, true, (70353/500000)⟩, ⟨236, true, (396/3125)⟩, ⟨468, true, (143081/1000000)⟩, ⟨156, true, (290331/1000000)⟩, ⟨157, true, (99527/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨127, true, (48827/250000)⟩, ⟨17, true, (134963/1000000)⟩, ⟨579, true, (62801/500000)⟩, ⟨16, true, (70353/500000)⟩, ⟨236, true, (396/3125)⟩, ⟨468, true, (143081/1000000)⟩, ⟨156, true, (290331/1000000)⟩, ⟨157, true, (99527/1000000)⟩, ⟨124, true, (348827/500000)⟩, ⟨467, true, (119523/1000000)⟩, ⟨479, true, (3367/31250)⟩, ⟨58, true, (694271/1000000)⟩, ⟨38, true, (24449/250000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (126989023/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 17, 31, 33, 36, 37, 38, 39, 40, 43, 44, 46, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 69] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 41, [13, 3, 24], ⟨13, true, (42309/125000)⟩⟩, ⟨.polynomial 43, [36, 2, 22], ⟨14, true, (320963/1000000)⟩⟩, ⟨.polynomial 44, [38, 34, 7], ⟨48, true, (329081/1000000)⟩⟩, ⟨.polynomial 45, [31, 3, 10], ⟨125, true, (77567/200000)⟩⟩, ⟨.polynomial 47, [24, 6, 23], ⟨569, true, (155801/500000)⟩⟩, ⟨.polynomial 49, [13, 34, 36, 1, 21], ⟨126, true, (29261/200000)⟩⟩, ⟨.polynomial 16, [31, 38, 12, 18, 30, 17, 23], ⟨356, true, (92971/500000)⟩⟩, ⟨.polynomial 52, [11, 1, 31], ⟨123, true, (14641/40000)⟩⟩]
def state36 : List Endpoint := [⟨123, true, (14641/40000)⟩, ⟨356, true, (92971/500000)⟩, ⟨126, true, (29261/200000)⟩, ⟨569, true, (155801/500000)⟩, ⟨125, true, (77567/200000)⟩, ⟨48, true, (329081/1000000)⟩, ⟨14, true, (320963/1000000)⟩, ⟨13, true, (42309/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [26, 1, 42, 21, 5, 34, 30], ⟨468, true, (71541/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [23, 32, 36, 13, 46, 8, 10], ⟨16, true, (35177/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [25, 29, 20, 19, 8, 0, 43], ⟨17, true, (33741/250000)⟩⟩, ⟨.polynomial 41, [24, 1, 35], ⟨13, true, (169237/500000)⟩⟩, ⟨.polynomial 44, [48, 44, 3], ⟨48, true, (164541/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [31, 6, 47, 26, 0, 39, 35], ⟨468, true, (143083/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [28, 37, 41, 18, 51, 2, 3], ⟨16, true, (140709/1000000)⟩⟩, ⟨.polynomial 41, [28, 0, 39], ⟨13, true, (13539/40000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (13539/40000)⟩, ⟨16, true, (140709/1000000)⟩, ⟨468, true, (143083/1000000)⟩, ⟨48, true, (164541/500000)⟩, ⟨13, true, (169237/500000)⟩, ⟨17, true, (33741/250000)⟩, ⟨16, true, (35177/250000)⟩, ⟨468, true, (71541/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨13, true, (13539/40000)⟩, ⟨468, true, (143083/1000000)⟩, ⟨123, true, (14641/40000)⟩, ⟨569, true, (155801/500000)⟩, ⟨124, true, (348827/500000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 2, 8, 11, 24, 27, 35, 40, 45, 46, 48, 52] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 44, [11, 10, 1], ⟨48, true, (329083/1000000)⟩⟩]
def state38 : List Endpoint := [⟨48, true, (329083/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-13539/40000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-329083/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-694271/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-14641/40000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-348827/500000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-155801/500000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (13539/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((13539/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (329083/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((329083/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨123, true, (14641/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((14641/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
  · have he := hb (⟨124, true, (348827/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((348827/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (155801/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((155801/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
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

def terminalBox : Box := [((31/251),(19613/40000)), ((31/251),(112163/250000)), ((541107/1000000),(220/251)), ((438727/1000000),(220/251)), ((126289/250000),(220/251)), ((4417/8000),(220/251)), ((59827/200000),(110777/200000)), ((43301/200000),(94251/200000)), ((333/1250),(83581/125000)), ((115879/250000),(156699/200000)), ((4571/6250),1), ((31/251),(484233/1000000)), ((31/251),(478787/1000000)), ((741839/1000000),1)]

def box0 : Box := [((31/251),(19613/40000)), ((31/251),(458893/1000000)), ((541107/1000000),(220/251)), ((109669/250000),(220/251)), ((502387/1000000),(220/251)), ((272993/500000),(220/251)), ((280909/1000000),(110777/200000)), ((43301/200000),(489481/1000000)), ((263571/1000000),(83581/125000)), ((115879/250000),(156699/200000)), ((4571/6250),1), ((31/251),(486221/1000000)), ((31/251),(480307/1000000)), ((73929/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(19613/40000)⟩, ⟨1,3,true,(109669/250000)⟩, ⟨2,10,true,(4571/6250)⟩, ⟨2,11,false,(486221/1000000)⟩, ⟨3,1,false,(458893/1000000)⟩, ⟨3,2,true,(541107/1000000)⟩, ⟨4,13,true,(73929/100000)⟩, ⟨5,5,true,(272993/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmpmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(19613/40000)), ((31/251),(448717/1000000)), ((541107/1000000),(220/251)), ((438727/1000000),(220/251)), ((12623/25000),(220/251)), ((272993/500000),(220/251)), ((74771/250000),(110777/200000)), ((43301/200000),(489481/1000000)), ((265007/1000000),(83581/125000)), ((115879/250000),(156699/200000)), ((4571/6250),1), ((31/251),(484401/1000000)), ((31/251),(478787/1000000)), ((741823/1000000),1)]
def cutGroup1 : List Cut := [⟨6,4,true,(12623/25000)⟩, ⟨6,12,false,(478787/1000000)⟩, ⟨7,8,true,(265007/1000000)⟩, ⟨8,1,false,(448717/1000000)⟩, ⟨8,6,true,(74771/250000)⟩, ⟨1,3,true,(438727/1000000)⟩, ⟨2,11,false,(484401/1000000)⟩, ⟨4,13,true,(741823/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(19613/40000)), ((31/251),(112163/250000)), ((541107/1000000),(220/251)), ((438727/1000000),(220/251)), ((126289/250000),(220/251)), ((552087/1000000),(220/251)), ((59827/200000),(110777/200000)), ((43301/200000),(235653/500000)), ((333/1250),(83581/125000)), ((115879/250000),(156699/200000)), ((4571/6250),1), ((31/251),(484233/1000000)), ((31/251),(478787/1000000)), ((741839/1000000),1)]
def cutGroup2 : List Cut := [⟨5,5,true,(552087/1000000)⟩, ⟨6,4,true,(126289/250000)⟩, ⟨9,7,false,(235653/500000)⟩, ⟨7,8,true,(333/1250)⟩, ⟨8,1,false,(112163/250000)⟩, ⟨8,6,true,(59827/200000)⟩, ⟨2,11,false,(484233/1000000)⟩, ⟨4,13,true,(741839/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨5,5,true,(4417/8000)⟩, ⟨9,7,false,(94251/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  exact coordinate_bounds p hbox hs hstate38


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-1806054877/100000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-669619131997/6275000000000))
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

def seeds : List Endpoint := [⟨569, false, (29616111/50200000)⟩, ⟨469, false, (8379604893/12600200000)⟩, ⟨146, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (331219283/3150050000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (127908637/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22727163/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (167780696763/502000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,6,9) false (8379604893/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((8379604893/12600200000))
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
    cap_seed hs (0,5,6) false (1048784285449/2008000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((1048784285449/2008000000000))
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
    cap_seed hs (0,3,9) true (52125441647/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52125441647/63001000000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (331219283/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-331219283/3150050000))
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
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (127908637/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-127908637/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (22727163/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-22727163/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (167780696763/502000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-167780696763/502000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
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
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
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
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 67, 60], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [20, 67, 60], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [52, 48, 34], ⟨245, true, (291147/1000000)⟩⟩, ⟨.polynomial 3, [72, 58, 68, 63, 15], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [77, 47, 75, 52, 9], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [55, 49, 53, 51, 11], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [80, 44, 75, 58, 15], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [76, 44, 3, 46, 25], ⟨356, true, (88753/500000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (88753/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨245, true, (291147/1000000)⟩, ⟨357, false, (100899/200000)⟩, ⟨356, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [47, 42, 46, 45, 7], ⟨138, true, (27771/250000)⟩⟩, ⟨.polynomial 9, [78, 32, 68, 1, 22], ⟨357, true, (77589/500000)⟩⟩, ⟨.polynomial 10, [81, 37, 67, 61, 26], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [79, 35, 68, 50, 25], ⟨139, true, (55561/500000)⟩⟩, ⟨.polynomial 12, [78, 57, 71, 65, 10], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 13, [6, 44, 71, 53, 28], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [62, 38, 3, 44, 17], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 15, [56, 70, 44, 8, 52, 76, 26], ⟨346, true, (126389/1000000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (126389/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨139, true, (55561/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (77589/500000)⟩, ⟨138, true, (27771/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [55, 71, 42, 9, 53, 74, 27], ⟨356, true, (46167/250000)⟩⟩, ⟨.polynomial 17, [85, 63, 54, 89, 13, 64, 26], ⟨16, true, (114741/1000000)⟩⟩, ⟨.polynomial 18, [81, 9, 73, 59, 79, 55, 36], ⟨468, true, (59381/500000)⟩⟩, ⟨.polynomial 19, [79, 10, 74, 58, 77, 56, 37], ⟨568, true, (216559/1000000)⟩⟩, ⟨.polynomial 20, [17, 57, 66, 61, 70, 59, 28], ⟨456, true, (44157/250000)⟩⟩, ⟨.polynomial 21, [71, 57, 63, 62, 70, 58, 29], ⟨467, true, (58107/500000)⟩⟩, ⟨.polynomial 22, [7, 76, 11, 6, 70, 59, 27], ⟨369, true, (98021/1000000)⟩⟩, ⟨.polynomial 23, [65, 8, 43, 74, 17, 51, 25], ⟨279, true, (130041/1000000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (130041/1000000)⟩, ⟨369, true, (98021/1000000)⟩, ⟨467, true, (58107/500000)⟩, ⟨456, true, (44157/250000)⟩, ⟨568, true, (216559/1000000)⟩, ⟨468, true, (59381/500000)⟩, ⟨16, true, (114741/1000000)⟩, ⟨356, true, (46167/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [10, 80, 82, 59, 17, 47, 43], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 25, [76, 45, 10, 67, 14, 3, 29], ⟨167, true, (24223/250000)⟩⟩, ⟨.polynomial 26, [77, 46, 54, 20, 75, 47, 27], ⟨127, true, (30881/200000)⟩⟩, ⟨.polynomial 27, [14, 86, 72], ⟨25, true, (288863/1000000)⟩⟩, ⟨.polynomial 28, [24, 10, 65], ⟨13, true, (15549/50000)⟩⟩, ⟨.polynomial 29, [25, 85, 64], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 30, [93, 85, 11], ⟨48, true, (152381/500000)⟩⟩, ⟨.polynomial 31, [85, 77, 14], ⟨235, true, (92667/250000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (92667/250000)⟩, ⟨48, true, (152381/500000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨13, true, (15549/50000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨127, true, (30881/200000)⟩, ⟨167, true, (24223/250000)⟩, ⟨678, true, (47159/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [82, 78, 11], ⟨245, true, (90657/250000)⟩⟩, ⟨.polynomial 33, [83, 75, 11], ⟨247, true, (151107/500000)⟩⟩, ⟨.polynomial 34, [79, 7, 59], ⟨125, true, (68081/200000)⟩⟩, ⟨.polynomial 35, [63, 13, 9], ⟨146, true, (153053/500000)⟩⟩, ⟨.polynomial 36, [61, 59, 10], ⟨156, true, (70723/250000)⟩⟩, ⟨.polynomial 37, [59, 50], ⟨59, true, (136553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 21, 98, 34, 7, 78, 69], ⟨468, true, (8601/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 29, 98, 9, 96, 27, 63], ⟨179, true, (47461/500000)⟩⟩]
def state4 : List Endpoint := [⟨179, true, (47461/500000)⟩, ⟨468, true, (8601/62500)⟩, ⟨59, true, (136553/1000000)⟩, ⟨156, true, (70723/250000)⟩, ⟨146, true, (153053/500000)⟩, ⟨125, true, (68081/200000)⟩, ⟨247, true, (151107/500000)⟩, ⟨245, true, (90657/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨179, true, (47461/500000)⟩, ⟨468, true, (8601/62500)⟩, ⟨59, true, (136553/1000000)⟩, ⟨156, true, (70723/250000)⟩, ⟨146, true, (153053/500000)⟩, ⟨125, true, (68081/200000)⟩, ⟨247, true, (151107/500000)⟩, ⟨245, true, (90657/250000)⟩, ⟨235, true, (92667/250000)⟩, ⟨13, true, (15549/50000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨127, true, (30881/200000)⟩, ⟨167, true, (24223/250000)⟩, ⟨678, true, (47159/500000)⟩, ⟨279, true, (130041/1000000)⟩, ⟨369, true, (98021/1000000)⟩, ⟨467, true, (58107/500000)⟩, ⟨456, true, (44157/250000)⟩, ⟨568, true, (216559/1000000)⟩, ⟨356, true, (46167/250000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (27771/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (127908637/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22727163/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 26, 29, 31, 33, 34, 35, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 68, 70, 71, 73, 75, 76, 77, 79, 80, 81, 82, 85, 86, 88, 90, 91, 92, 95, 96, 97, 99, 100, 102, 103, 104, 109, 110, 111, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [38, 47, 68, 70, 75, 19], ⟨357, true, (156453/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [38, 19, 68, 72, 76, 25], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [39, 20, 69, 73, 80, 10, 68], ⟨236, true, (122461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [40, 21, 70, 74, 47, 24], ⟨356, false, (473389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [36, 19, 29, 1, 81, 13, 73], ⟨16, true, (32741/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [36, 22, 67, 69, 70, 10], ⟨126, true, (139419/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [37, 23, 68, 70, 36, 59], ⟨146, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [38, 24, 69, 71, 36, 58], ⟨469, false, (627687/1000000)⟩⟩]
def state5 : List Endpoint := [⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨126, true, (139419/1000000)⟩, ⟨16, true, (32741/250000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨236, true, (122461/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨357, true, (156453/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [38, 12, 2, 72, 74, 66, 31], ⟨368, true, (47459/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [39, 59, 20, 15, 44, 42], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [40, 60, 21, 16, 73, 30], ⟨479, true, (107329/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 23, 27, 61, 62, 59, 57], ⟨579, true, (6037/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [4, 57, 1, 28, 86, 7, 81], ⟨17, true, (127049/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [5, 58, 2, 29, 78, 7, 35], ⟨127, true, (96421/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [41, 59, 2, 61, 24, 90, 40], ⟨27, true, (125489/1000000)⟩⟩, ⟨.polynomial 38, [62, 28], ⟨58, true, (86771/125000)⟩⟩]
def state6 : List Endpoint := [⟨58, true, (86771/125000)⟩, ⟨27, true, (125489/1000000)⟩, ⟨127, true, (96421/500000)⟩, ⟨17, true, (127049/1000000)⟩, ⟨579, true, (6037/50000)⟩, ⟨479, true, (107329/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (47459/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [76, 28], ⟨124, true, (348371/500000)⟩⟩, ⟨.polynomial 40, [2, 87, 78], ⟨25, true, (311489/1000000)⟩⟩, ⟨.polynomial 41, [16, 13, 74], ⟨13, true, (16427/50000)⟩⟩, ⟨.polynomial 42, [17, 87, 73], ⟨37, true, (18161/62500)⟩⟩, ⟨.polynomial 43, [92, 7, 70], ⟨14, true, (313049/1000000)⟩⟩, ⟨.polynomial 44, [94, 88, 22], ⟨48, true, (10113/31250)⟩⟩, ⟨.polynomial 45, [83, 8, 71], ⟨125, true, (189421/500000)⟩⟩, ⟨.polynomial 46, [84, 37, 11], ⟨259, true, (343781/1000000)⟩⟩]
def state7 : List Endpoint := [⟨259, true, (343781/1000000)⟩, ⟨125, true, (189421/500000)⟩, ⟨48, true, (10113/31250)⟩, ⟨14, true, (313049/1000000)⟩, ⟨37, true, (18161/62500)⟩, ⟨13, true, (16427/50000)⟩, ⟨25, true, (311489/1000000)⟩, ⟨124, true, (348371/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨259, true, (343781/1000000)⟩, ⟨125, true, (189421/500000)⟩, ⟨48, true, (10113/31250)⟩, ⟨14, true, (313049/1000000)⟩, ⟨37, true, (18161/62500)⟩, ⟨13, true, (16427/50000)⟩, ⟨25, true, (311489/1000000)⟩, ⟨124, true, (348371/500000)⟩, ⟨58, true, (86771/125000)⟩, ⟨127, true, (96421/500000)⟩, ⟨17, true, (127049/1000000)⟩, ⟨579, true, (6037/50000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (47459/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨236, true, (122461/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨357, true, (156453/1000000)⟩, ⟨179, true, (47461/500000)⟩, ⟨59, true, (136553/1000000)⟩, ⟨156, true, (70723/250000)⟩, ⟨247, true, (151107/500000)⟩, ⟨245, true, (90657/250000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (127908637/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22727163/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 20, 21, 22, 23, 24, 26, 27, 30, 31, 44, 45, 52, 53, 54, 55, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 47, [43, 11, 42], ⟨569, true, (15337/50000)⟩⟩, ⟨.polynomial 48, [68, 63, 6, 22, 40], ⟨15, true, (132231/1000000)⟩⟩, ⟨.polynomial 49, [9, 58, 60, 3, 32], ⟨126, true, (14497/100000)⟩⟩, ⟨.polynomial 5, [61, 3, 60, 59, 33], ⟨269, true, (69937/500000)⟩⟩, ⟨.polynomial 6, [73, 30, 71, 63, 36], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 8, [56, 18, 31, 55, 21], ⟨138, true, (971/8000)⟩⟩, ⟨.polynomial 10, [74, 31, 68, 13, 44], ⟨129, true, (49061/500000)⟩⟩, ⟨.polynomial 11, [12, 51, 69, 58, 43], ⟨139, true, (59051/500000)⟩⟩]
def state8 : List Endpoint := [⟨139, true, (59051/500000)⟩, ⟨129, true, (49061/500000)⟩, ⟨138, true, (971/8000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨269, true, (69937/500000)⟩, ⟨126, true, (14497/100000)⟩, ⟨15, true, (132231/1000000)⟩, ⟨569, true, (15337/50000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [3, 55, 16, 60, 45], ⟨358, true, (24453/250000)⟩⟩, ⟨.polynomial 14, [66, 53, 2, 55, 36], ⟨149, true, (97833/1000000)⟩⟩, ⟨.polynomial 50, [60, 18, 23, 8, 4, 74, 51], ⟨168, true, (126609/1000000)⟩⟩, ⟨.polynomial 16, [62, 71, 33, 6, 61, 19, 44], ⟨356, true, (18541/100000)⟩⟩, ⟨.polynomial 17, [17, 68, 62, 18, 30, 13, 44], ⟨16, true, (65831/500000)⟩⟩, ⟨.polynomial 19, [77, 7, 73, 64, 21, 63, 53], ⟨568, true, (220933/1000000)⟩⟩, ⟨.polynomial 20, [38, 64, 70, 67, 72, 65, 45], ⟨456, true, (186701/1000000)⟩⟩, ⟨.polynomial 21, [73, 64, 69, 68, 38, 65, 46], ⟨467, true, (23897/200000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (23897/200000)⟩, ⟨456, true, (186701/1000000)⟩, ⟨568, true, (220933/1000000)⟩, ⟨16, true, (65831/500000)⟩, ⟨356, true, (18541/100000)⟩, ⟨168, true, (126609/1000000)⟩, ⟨149, true, (97833/1000000)⟩, ⟨358, true, (24453/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 23, [70, 6, 58, 23, 12, 61, 31], ⟨279, true, (139363/1000000)⟩⟩, ⟨.polynomial 51, [41, 37, 63, 26, 17, 62, 45], ⟨157, true, (96209/1000000)⟩⟩, ⟨.polynomial 24, [9, 79, 26, 66, 13, 61, 59], ⟨678, true, (94407/1000000)⟩⟩, ⟨.polynomial 25, [26, 61, 9, 73, 12, 3, 47], ⟨167, true, (24421/250000)⟩⟩, ⟨.polynomial 28, [38, 7, 70], ⟨13, true, (164619/500000)⟩⟩, ⟨.polynomial 52, [38, 18, 71], ⟨123, true, (360431/1000000)⟩⟩, ⟨.polynomial 32, [80, 78, 7], ⟨245, true, (372701/1000000)⟩⟩, ⟨.polynomial 33, [81, 77, 7], ⟨247, true, (61097/200000)⟩⟩]
def state10 : List Endpoint := [⟨247, true, (61097/200000)⟩, ⟨245, true, (372701/1000000)⟩, ⟨123, true, (360431/1000000)⟩, ⟨13, true, (164619/500000)⟩, ⟨167, true, (24421/250000)⟩, ⟨678, true, (94407/1000000)⟩, ⟨157, true, (96209/1000000)⟩, ⟨279, true, (139363/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 34, [79, 33, 6], ⟨125, true, (382051/1000000)⟩⟩, ⟨.polynomial 35, [70, 9, 5], ⟨146, true, (310169/1000000)⟩⟩, ⟨.polynomial 36, [8, 69, 6], ⟨156, true, (286893/1000000)⟩⟩, ⟨.polynomial 37, [26, 62], ⟨59, true, (15013/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 16, 92, 46, 30, 80, 75], ⟨468, true, (141783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 48, 92, 33, 91, 21, 73], ⟨179, true, (95663/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [65, 73, 91, 93, 97, 18], ⟨357, true, (31317/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [65, 17, 91, 95, 98, 26], ⟨36, true, (52381/500000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (52381/500000)⟩, ⟨357, true, (31317/200000)⟩, ⟨179, true, (95663/1000000)⟩, ⟨468, true, (141783/1000000)⟩, ⟨59, true, (15013/100000)⟩, ⟨156, true, (286893/1000000)⟩, ⟨146, true, (310169/1000000)⟩, ⟨125, true, (382051/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [66, 18, 92, 96, 73, 23], ⟨356, false, (5917/12500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [66, 22, 93, 20, 102, 11, 92], ⟨236, true, (126029/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [46, 82, 88, 0, 102, 13, 44], ⟨16, true, (137513/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [65, 20, 91, 93, 42, 10], ⟨126, true, (72701/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 10, 0, 94, 95, 88, 30], ⟨368, true, (9601/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [66, 82, 46, 13, 94, 27], ⟨479, true, (53867/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [53, 18, 22, 83, 84, 82, 37], ⟨579, true, (124877/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [53, 81, 1, 23, 42, 4, 101], ⟨17, true, (133243/1000000)⟩⟩]
def state12 : List Endpoint := [⟨17, true, (133243/1000000)⟩, ⟨579, true, (124877/1000000)⟩, ⟨479, true, (53867/500000)⟩, ⟨368, true, (9601/100000)⟩, ⟨126, true, (72701/500000)⟩, ⟨16, true, (137513/1000000)⟩, ⟨236, true, (126029/1000000)⟩, ⟨356, false, (5917/12500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨17, true, (133243/1000000)⟩, ⟨579, true, (124877/1000000)⟩, ⟨479, true, (53867/500000)⟩, ⟨368, true, (9601/100000)⟩, ⟨126, true, (72701/500000)⟩, ⟨16, true, (137513/1000000)⟩, ⟨236, true, (126029/1000000)⟩, ⟨356, false, (5917/12500)⟩, ⟨36, true, (52381/500000)⟩, ⟨357, true, (31317/200000)⟩, ⟨179, true, (95663/1000000)⟩, ⟨468, true, (141783/1000000)⟩, ⟨59, true, (15013/100000)⟩, ⟨156, true, (286893/1000000)⟩, ⟨247, true, (61097/200000)⟩, ⟨245, true, (372701/1000000)⟩, ⟨167, true, (24421/250000)⟩, ⟨678, true, (94407/1000000)⟩, ⟨157, true, (96209/1000000)⟩, ⟨279, true, (139363/1000000)⟩, ⟨467, true, (23897/200000)⟩, ⟨149, true, (97833/1000000)⟩, ⟨358, true, (24453/250000)⟩, ⟨129, true, (49061/500000)⟩, ⟨124, true, (348371/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (127908637/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22727163/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 20, 21, 22, 23, 24, 30, 31, 33, 47, 52, 54, 55, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [26, 43, 2, 20, 24, 4, 23], ⟨127, true, (19493/100000)⟩⟩, ⟨.polynomial 38, [45, 18], ⟨58, true, (694257/1000000)⟩⟩, ⟨.polynomial 39, [57, 18], ⟨124, true, (348767/500000)⟩⟩, ⟨.polynomial 41, [11, 8, 54], ⟨13, true, (13411/40000)⟩⟩, ⟨.polynomial 42, [12, 66, 53], ⟨37, true, (145381/500000)⟩⟩, ⟨.polynomial 43, [71, 5, 51], ⟨14, true, (319243/1000000)⟩⟩, ⟨.polynomial 44, [73, 67, 17], ⟨48, true, (327783/1000000)⟩⟩, ⟨.polynomial 45, [63, 6, 25], ⟨125, true, (384139/1000000)⟩⟩]
def state13 : List Endpoint := [⟨125, true, (384139/1000000)⟩, ⟨48, true, (327783/1000000)⟩, ⟨14, true, (319243/1000000)⟩, ⟨37, true, (145381/500000)⟩, ⟨13, true, (13411/40000)⟩, ⟨124, true, (348767/500000)⟩, ⟨58, true, (694257/1000000)⟩, ⟨127, true, (19493/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 46, [64, 27, 9], ⟨259, true, (8931/25000)⟩⟩, ⟨.polynomial 47, [53, 10, 52], ⟨569, true, (310877/1000000)⟩⟩, ⟨.polynomial 48, [78, 73, 6, 22, 50], ⟨15, true, (34711/250000)⟩⟩, ⟨.polynomial 49, [8, 68, 70, 3, 42], ⟨126, true, (14579/100000)⟩⟩, ⟨.polynomial 5, [71, 3, 70, 69, 43], ⟨269, true, (17711/125000)⟩⟩, ⟨.polynomial 6, [83, 35, 81, 73, 46], ⟨38, true, (19559/200000)⟩⟩, ⟨.polynomial 8, [66, 17, 36, 65, 21], ⟨138, true, (7661/62500)⟩⟩, ⟨.polynomial 10, [84, 36, 78, 12, 54], ⟨129, true, (49117/500000)⟩⟩]
def state14 : List Endpoint := [⟨129, true, (49117/500000)⟩, ⟨138, true, (7661/62500)⟩, ⟨38, true, (19559/200000)⟩, ⟨269, true, (17711/125000)⟩, ⟨126, true, (14579/100000)⟩, ⟨15, true, (34711/250000)⟩, ⟨569, true, (310877/1000000)⟩, ⟨259, true, (8931/25000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 11, [12, 61, 79, 68, 53], ⟨139, true, (119051/1000000)⟩⟩, ⟨.polynomial 13, [3, 65, 15, 70, 55], ⟨358, true, (3057/31250)⟩⟩, ⟨.polynomial 14, [76, 63, 2, 65, 46], ⟨149, true, (97847/1000000)⟩⟩, ⟨.polynomial 50, [70, 17, 22, 8, 4, 84, 61], ⟨168, true, (12789/100000)⟩⟩, ⟨.polynomial 16, [72, 81, 33, 6, 71, 18, 54], ⟨356, true, (37189/200000)⟩⟩, ⟨.polynomial 19, [86, 6, 82, 73, 19, 72, 62], ⟨568, true, (221453/1000000)⟩⟩, ⟨.polynomial 20, [37, 73, 79, 76, 81, 74, 54], ⟨456, true, (4703/25000)⟩⟩, ⟨.polynomial 21, [82, 73, 78, 77, 37, 74, 55], ⟨467, true, (59973/500000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (59973/500000)⟩, ⟨456, true, (4703/25000)⟩, ⟨568, true, (221453/1000000)⟩, ⟨356, true, (37189/200000)⟩, ⟨168, true, (12789/100000)⟩, ⟨149, true, (97847/1000000)⟩, ⟨358, true, (3057/31250)⟩, ⟨139, true, (119051/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [79, 5, 67, 21, 11, 70, 51], ⟨279, true, (69877/500000)⟩⟩, ⟨.polynomial 51, [40, 35, 72, 24, 16, 71, 54], ⟨157, true, (19853/200000)⟩⟩, ⟨.polynomial 24, [8, 88, 24, 75, 12, 70, 68], ⟨678, true, (94419/1000000)⟩⟩, ⟨.polynomial 25, [24, 70, 8, 82, 11, 3, 56], ⟨167, true, (24459/250000)⟩⟩, ⟨.polynomial 52, [34, 16, 79], ⟨123, true, (364819/1000000)⟩⟩, ⟨.polynomial 32, [88, 86, 6], ⟨245, true, (9353/25000)⟩⟩, ⟨.polynomial 33, [89, 85, 6], ⟨247, true, (152973/500000)⟩⟩, ⟨.polynomial 34, [87, 30, 5], ⟨125, true, (77439/200000)⟩⟩]
def state16 : List Endpoint := [⟨125, true, (77439/200000)⟩, ⟨247, true, (152973/500000)⟩, ⟨245, true, (9353/25000)⟩, ⟨123, true, (364819/1000000)⟩, ⟨167, true, (24459/250000)⟩, ⟨678, true, (94419/1000000)⟩, ⟨157, true, (19853/200000)⟩, ⟨279, true, (69877/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 35, [78, 8, 4], ⟨146, true, (155391/500000)⟩⟩, ⟨.polynomial 36, [7, 77, 5], ⟨156, true, (290101/1000000)⟩⟩, ⟨.polynomial 37, [24, 70], ⟨59, true, (30431/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 14, 100, 43, 28, 88, 83], ⟨468, true, (17851/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 45, 100, 31, 99, 19, 81], ⟨179, true, (23941/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [73, 81, 99, 101, 105, 16], ⟨357, true, (3917/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [73, 16, 99, 103, 106, 24], ⟨36, true, (52383/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [74, 17, 100, 104, 81, 21], ⟨356, false, (118339/250000)⟩⟩]
def state17 : List Endpoint := [⟨356, false, (118339/250000)⟩, ⟨36, true, (52383/500000)⟩, ⟨357, true, (3917/25000)⟩, ⟨179, true, (23941/250000)⟩, ⟨468, true, (17851/125000)⟩, ⟨59, true, (30431/200000)⟩, ⟨156, true, (290101/1000000)⟩, ⟨146, true, (155391/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨356, false, (118339/250000)⟩, ⟨36, true, (52383/500000)⟩, ⟨357, true, (3917/25000)⟩, ⟨179, true, (23941/250000)⟩, ⟨468, true, (17851/125000)⟩, ⟨59, true, (30431/200000)⟩, ⟨156, true, (290101/1000000)⟩, ⟨146, true, (155391/500000)⟩, ⟨125, true, (77439/200000)⟩, ⟨247, true, (152973/500000)⟩, ⟨245, true, (9353/25000)⟩, ⟨123, true, (364819/1000000)⟩, ⟨167, true, (24459/250000)⟩, ⟨678, true, (94419/1000000)⟩, ⟨157, true, (19853/200000)⟩, ⟨279, true, (69877/500000)⟩, ⟨467, true, (59973/500000)⟩, ⟨456, true, (4703/25000)⟩, ⟨168, true, (12789/100000)⟩, ⟨149, true, (97847/1000000)⟩, ⟨358, true, (3057/31250)⟩, ⟨129, true, (49117/500000)⟩, ⟨138, true, (7661/62500)⟩, ⟨569, true, (310877/1000000)⟩, ⟨14, true, (319243/1000000)⟩, ⟨13, true, (13411/40000)⟩, ⟨124, true, (348767/500000)⟩, ⟨127, true, (19493/100000)⟩, ⟨17, true, (133243/1000000)⟩, ⟨16, true, (137513/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (127908637/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22727163/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 30, 34, 36, 37, 39, 40, 45, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [39, 18, 66, 29, 75, 11, 65], ⟨236, true, (126571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [31, 55, 61, 0, 75, 26, 29], ⟨16, true, (5593/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [38, 19, 64, 66, 28, 10], ⟨126, true, (73101/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [38, 10, 0, 67, 68, 61, 25], ⟨368, true, (48069/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [39, 55, 31, 13, 67, 23], ⟨479, true, (10779/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [37, 17, 21, 56, 57, 55, 28], ⟨579, true, (62747/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [37, 54, 1, 22, 30, 4, 74], ⟨17, true, (134561/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [38, 55, 2, 23, 33, 4, 28], ⟨127, true, (39053/200000)⟩⟩]
def state18 : List Endpoint := [⟨127, true, (39053/200000)⟩, ⟨17, true, (134561/1000000)⟩, ⟨579, true, (62747/500000)⟩, ⟨479, true, (10779/100000)⟩, ⟨368, true, (48069/500000)⟩, ⟨126, true, (73101/500000)⟩, ⟨16, true, (5593/40000)⟩, ⟨236, true, (126571/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 38, [57, 21], ⟨58, true, (694269/1000000)⟩⟩, ⟨.polynomial 39, [69, 21], ⟨124, true, (348843/500000)⟩⟩, ⟨.polynomial 41, [11, 8, 66], ⟨13, true, (337591/1000000)⟩⟩, ⟨.polynomial 42, [12, 78, 65], ⟨37, true, (145383/500000)⟩⟩, ⟨.polynomial 43, [83, 5, 63], ⟨14, true, (320561/1000000)⟩⟩, ⟨.polynomial 44, [85, 79, 17], ⟨48, true, (41101/125000)⟩⟩, ⟨.polynomial 45, [75, 6, 28], ⟨125, true, (38753/100000)⟩⟩, ⟨.polynomial 46, [76, 30, 9], ⟨259, true, (44781/125000)⟩⟩]
def state19 : List Endpoint := [⟨259, true, (44781/125000)⟩, ⟨125, true, (38753/100000)⟩, ⟨48, true, (41101/125000)⟩, ⟨14, true, (320561/1000000)⟩, ⟨37, true, (145383/500000)⟩, ⟨13, true, (337591/1000000)⟩, ⟨124, true, (348843/500000)⟩, ⟨58, true, (694269/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 47, [65, 10, 64], ⟨569, true, (155747/500000)⟩⟩, ⟨.polynomial 48, [90, 85, 6, 22, 62], ⟨15, true, (140091/1000000)⟩⟩, ⟨.polynomial 49, [8, 80, 82, 3, 54], ⟨126, true, (36567/250000)⟩⟩, ⟨.polynomial 5, [83, 3, 82, 81, 55], ⟨269, true, (2216/15625)⟩⟩, ⟨.polynomial 6, [95, 40, 93, 85, 58], ⟨38, true, (24449/250000)⟩⟩, ⟨.polynomial 8, [78, 17, 41, 77, 21], ⟨138, true, (122717/1000000)⟩⟩, ⟨.polynomial 10, [96, 41, 90, 12, 66], ⟨129, true, (49127/500000)⟩⟩, ⟨.polynomial 11, [12, 73, 91, 80, 65], ⟨139, true, (59689/500000)⟩⟩]
def state20 : List Endpoint := [⟨139, true, (59689/500000)⟩, ⟨129, true, (49127/500000)⟩, ⟨138, true, (122717/1000000)⟩, ⟨38, true, (24449/250000)⟩, ⟨269, true, (2216/15625)⟩, ⟨126, true, (36567/250000)⟩, ⟨15, true, (140091/1000000)⟩, ⟨569, true, (155747/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 13, [3, 77, 15, 82, 67], ⟨358, true, (48913/500000)⟩⟩, ⟨.polynomial 14, [88, 75, 2, 77, 58], ⟨149, true, (97849/1000000)⟩⟩, ⟨.polynomial 50, [82, 17, 22, 8, 4, 96, 73], ⟨168, true, (128093/1000000)⟩⟩, ⟨.polynomial 16, [84, 93, 33, 6, 83, 18, 66], ⟨356, true, (46591/250000)⟩⟩, ⟨.polynomial 19, [98, 6, 94, 85, 19, 84, 74], ⟨568, true, (110757/500000)⟩⟩, ⟨.polynomial 20, [39, 85, 91, 88, 93, 86, 66], ⟨456, true, (1177/6250)⟩⟩, ⟨.polynomial 21, [94, 85, 90, 89, 39, 86, 67], ⟨467, true, (120011/1000000)⟩⟩, ⟨.polynomial 23, [91, 5, 79, 21, 11, 82, 63], ⟨279, true, (139797/1000000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (139797/1000000)⟩, ⟨467, true, (120011/1000000)⟩, ⟨456, true, (1177/6250)⟩, ⟨568, true, (110757/500000)⟩, ⟨356, true, (46591/250000)⟩, ⟨168, true, (128093/1000000)⟩, ⟨149, true, (97849/1000000)⟩, ⟨358, true, (48913/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨279, true, (139797/1000000)⟩, ⟨467, true, (120011/1000000)⟩, ⟨456, true, (1177/6250)⟩, ⟨568, true, (110757/500000)⟩, ⟨356, true, (46591/250000)⟩, ⟨168, true, (128093/1000000)⟩, ⟨149, true, (97849/1000000)⟩, ⟨358, true, (48913/500000)⟩, ⟨139, true, (59689/500000)⟩, ⟨129, true, (49127/500000)⟩, ⟨138, true, (122717/1000000)⟩, ⟨38, true, (24449/250000)⟩, ⟨126, true, (36567/250000)⟩, ⟨569, true, (155747/500000)⟩, ⟨259, true, (44781/125000)⟩, ⟨48, true, (41101/125000)⟩, ⟨14, true, (320561/1000000)⟩, ⟨37, true, (145383/500000)⟩, ⟨13, true, (337591/1000000)⟩, ⟨124, true, (348843/500000)⟩, ⟨58, true, (694269/1000000)⟩, ⟨127, true, (39053/200000)⟩, ⟨17, true, (134561/1000000)⟩, ⟨16, true, (5593/40000)⟩, ⟨236, true, (126571/1000000)⟩, ⟨36, true, (52383/500000)⟩, ⟨357, true, (3917/25000)⟩, ⟨179, true, (23941/250000)⟩, ⟨245, true, (9353/25000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (127908637/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22727163/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 33, 34, 35, 42, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 51, [28, 27, 48, 21, 14, 47, 33], ⟨157, true, (19921/200000)⟩⟩, ⟨.polynomial 24, [8, 64, 21, 51, 12, 46, 44], ⟨678, true, (94421/1000000)⟩⟩, ⟨.polynomial 25, [21, 46, 8, 58, 11, 3, 35], ⟨167, true, (48931/500000)⟩⟩, ⟨.polynomial 52, [27, 15, 55], ⟨123, true, (365839/1000000)⟩⟩, ⟨.polynomial 32, [64, 62, 6], ⟨245, true, (4679/12500)⟩⟩, ⟨.polynomial 33, [65, 61, 6], ⟨247, true, (306011/1000000)⟩⟩, ⟨.polynomial 34, [63, 27, 5], ⟨125, true, (38787/100000)⟩⟩, ⟨.polynomial 35, [54, 8, 4], ⟨146, true, (310873/1000000)⟩⟩]
def state22 : List Endpoint := [⟨146, true, (310873/1000000)⟩, ⟨125, true, (38787/100000)⟩, ⟨247, true, (306011/1000000)⟩, ⟨245, true, (4679/12500)⟩, ⟨123, true, (365839/1000000)⟩, ⟨167, true, (48931/500000)⟩, ⟨678, true, (94421/1000000)⟩, ⟨157, true, (19921/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [7, 53, 5], ⟨156, true, (290467/1000000)⟩⟩, ⟨.polynomial 37, [22, 48], ⟨59, true, (152457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [53, 14, 76, 35, 25, 64, 59], ⟨468, true, (71569/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [54, 37, 76, 28, 75, 19, 57], ⟨179, true, (47899/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [51, 57, 75, 77, 81, 16], ⟨357, true, (31351/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [51, 16, 75, 79, 56, 20], ⟨356, false, (94671/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [51, 19, 76, 37, 85, 10, 75], ⟨236, true, (126697/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [44, 65, 71, 0, 85, 33, 37], ⟨16, true, (70241/500000)⟩⟩]
def state23 : List Endpoint := [⟨16, true, (70241/500000)⟩, ⟨236, true, (126697/1000000)⟩, ⟨356, false, (94671/200000)⟩, ⟨357, true, (31351/200000)⟩, ⟨179, true, (47899/500000)⟩, ⟨468, true, (71569/500000)⟩, ⟨59, true, (152457/1000000)⟩, ⟨156, true, (290467/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [51, 18, 74, 76, 35, 9], ⟨126, true, (73157/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 9, 0, 77, 78, 71, 27], ⟨368, true, (96153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [52, 65, 39, 12, 77, 24], ⟨479, true, (53899/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [50, 16, 20, 66, 67, 65, 32], ⟨579, true, (62793/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [50, 64, 1, 21, 36, 4, 84], ⟨17, true, (13487/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [51, 65, 2, 22, 40, 4, 30], ⟨127, true, (195321/1000000)⟩⟩, ⟨.polynomial 38, [67, 20], ⟨58, true, (694271/1000000)⟩⟩, ⟨.polynomial 39, [79, 20], ⟨124, true, (43607/62500)⟩⟩]
def state24 : List Endpoint := [⟨124, true, (43607/62500)⟩, ⟨58, true, (694271/1000000)⟩, ⟨127, true, (195321/1000000)⟩, ⟨17, true, (13487/100000)⟩, ⟨579, true, (62793/500000)⟩, ⟨479, true, (53899/500000)⟩, ⟨368, true, (96153/1000000)⟩, ⟨126, true, (73157/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 41, [49, 8, 76], ⟨13, true, (42281/125000)⟩⟩, ⟨.polynomial 43, [92, 4, 72], ⟨14, true, (32087/100000)⟩⟩, ⟨.polynomial 44, [94, 88, 15], ⟨48, true, (164569/500000)⟩⟩, ⟨.polynomial 45, [84, 5, 26], ⟨125, true, (193963/500000)⟩⟩, ⟨.polynomial 46, [85, 28, 8], ⟨259, true, (358383/1000000)⟩⟩, ⟨.polynomial 47, [74, 9, 73], ⟨569, true, (155793/500000)⟩⟩, ⟨.polynomial 48, [99, 94, 5, 20, 72], ⟨15, true, (28067/200000)⟩⟩, ⟨.polynomial 49, [7, 89, 91, 3, 66], ⟨126, true, (5853/40000)⟩⟩]
def state25 : List Endpoint := [⟨126, true, (5853/40000)⟩, ⟨15, true, (28067/200000)⟩, ⟨569, true, (155793/500000)⟩, ⟨259, true, (358383/1000000)⟩, ⟨125, true, (193963/500000)⟩, ⟨48, true, (164569/500000)⟩, ⟨14, true, (32087/100000)⟩, ⟨13, true, (42281/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨126, true, (5853/40000)⟩, ⟨15, true, (28067/200000)⟩, ⟨569, true, (155793/500000)⟩, ⟨259, true, (358383/1000000)⟩, ⟨48, true, (164569/500000)⟩, ⟨14, true, (32087/100000)⟩, ⟨13, true, (42281/125000)⟩, ⟨124, true, (43607/62500)⟩, ⟨58, true, (694271/1000000)⟩, ⟨127, true, (195321/1000000)⟩, ⟨17, true, (13487/100000)⟩, ⟨368, true, (96153/1000000)⟩, ⟨16, true, (70241/500000)⟩, ⟨236, true, (126697/1000000)⟩, ⟨356, false, (94671/200000)⟩, ⟨357, true, (31351/200000)⟩, ⟨179, true, (47899/500000)⟩, ⟨156, true, (290467/1000000)⟩, ⟨247, true, (306011/1000000)⟩, ⟨245, true, (4679/12500)⟩, ⟨149, true, (97849/1000000)⟩, ⟨358, true, (48913/500000)⟩, ⟨38, true, (24449/250000)⟩, ⟨37, true, (145383/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (127908637/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22727163/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 19, 20, 23, 26, 27, 38, 39, 43, 49, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 5, [55, 3, 54, 53, 31], ⟨269, true, (70921/500000)⟩⟩, ⟨.polynomial 8, [49, 12, 22, 48, 15], ⟨138, true, (61367/500000)⟩⟩, ⟨.polynomial 10, [66, 22, 61, 9, 38], ⟨129, true, (49129/500000)⟩⟩, ⟨.polynomial 11, [9, 44, 62, 51, 38], ⟨139, true, (11947/100000)⟩⟩, ⟨.polynomial 14, [58, 45, 1, 47, 32], ⟨149, true, (1957/20000)⟩⟩, ⟨.polynomial 50, [52, 13, 16, 6, 3, 66, 43], ⟨168, true, (2002/15625)⟩⟩, ⟨.polynomial 16, [54, 63, 23, 28, 53, 14, 39], ⟨356, true, (46603/250000)⟩⟩, ⟨.polynomial 20, [26, 54, 60, 57, 62, 55, 39], ⟨456, true, (47087/250000)⟩⟩]
def state26 : List Endpoint := [⟨456, true, (47087/250000)⟩, ⟨356, true, (46603/250000)⟩, ⟨168, true, (2002/15625)⟩, ⟨149, true, (1957/20000)⟩, ⟨139, true, (11947/100000)⟩, ⟨129, true, (49129/500000)⟩, ⟨138, true, (61367/500000)⟩, ⟨269, true, (70921/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 21, [63, 54, 59, 58, 26, 55, 40], ⟨467, true, (6001/50000)⟩⟩, ⟨.polynomial 23, [60, 4, 48, 16, 8, 51, 36], ⟨279, true, (34951/250000)⟩⟩, ⟨.polynomial 51, [29, 26, 53, 19, 13, 52, 39], ⟨157, true, (49831/500000)⟩⟩, ⟨.polynomial 25, [18, 50, 6, 62, 8, 2, 40], ⟨167, true, (97867/1000000)⟩⟩, ⟨.polynomial 52, [25, 12, 59], ⟨123, true, (183011/500000)⟩⟩, ⟨.polynomial 32, [68, 66, 5], ⟨245, true, (93587/250000)⟩⟩, ⟨.polynomial 33, [69, 65, 5], ⟨247, true, (15301/50000)⟩⟩, ⟨.polynomial 34, [67, 24, 4], ⟨125, true, (387983/1000000)⟩⟩]
def state27 : List Endpoint := [⟨125, true, (387983/1000000)⟩, ⟨247, true, (15301/50000)⟩, ⟨245, true, (93587/250000)⟩, ⟨123, true, (183011/500000)⟩, ⟨167, true, (97867/1000000)⟩, ⟨157, true, (49831/500000)⟩, ⟨279, true, (34951/250000)⟩, ⟨467, true, (6001/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 35, [58, 7, 4], ⟨146, true, (310887/1000000)⟩⟩, ⟨.polynomial 36, [6, 57, 5], ⟨156, true, (290529/1000000)⟩⟩, ⟨.polynomial 37, [20, 52], ⟨59, true, (76251/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 12, 80, 43, 23, 68, 63], ⟨468, true, (143221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 35, 80, 43, 79, 16, 61], ⟨179, true, (1497/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [55, 61, 79, 81, 84, 14], ⟨357, true, (39191/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [55, 16, 79, 34, 87, 9, 78], ⟨236, true, (396/3125)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [48, 68, 74, 0, 87, 29, 33], ⟨16, true, (140653/1000000)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (140653/1000000)⟩, ⟨236, true, (396/3125)⟩, ⟨357, true, (39191/250000)⟩, ⟨179, true, (1497/15625)⟩, ⟨468, true, (143221/1000000)⟩, ⟨59, true, (76251/500000)⟩, ⟨156, true, (290529/1000000)⟩, ⟨146, true, (310887/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [55, 16, 77, 79, 31, 8], ⟨126, true, (36583/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 8, 0, 80, 81, 74, 23], ⟨368, true, (48077/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [56, 68, 35, 11, 80, 21], ⟨479, true, (539/5000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [54, 15, 18, 69, 70, 68, 29], ⟨579, true, (125599/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [54, 67, 1, 19, 33, 4, 87], ⟨17, true, (26989/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [55, 68, 2, 20, 36, 4, 26], ⟨127, true, (195331/1000000)⟩⟩, ⟨.polynomial 39, [81, 18], ⟨124, true, (697717/1000000)⟩⟩, ⟨.polynomial 41, [55, 7, 78], ⟨13, true, (338419/1000000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (338419/1000000)⟩, ⟨124, true, (697717/1000000)⟩, ⟨127, true, (195331/1000000)⟩, ⟨17, true, (26989/200000)⟩, ⟨579, true, (125599/1000000)⟩, ⟨479, true, (539/5000)⟩, ⟨368, true, (48077/500000)⟩, ⟨126, true, (36583/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨13, true, (338419/1000000)⟩, ⟨124, true, (697717/1000000)⟩, ⟨127, true, (195331/1000000)⟩, ⟨17, true, (26989/200000)⟩, ⟨579, true, (125599/1000000)⟩, ⟨479, true, (539/5000)⟩, ⟨368, true, (48077/500000)⟩, ⟨16, true, (140653/1000000)⟩, ⟨236, true, (396/3125)⟩, ⟨357, true, (39191/250000)⟩, ⟨179, true, (1497/15625)⟩, ⟨468, true, (143221/1000000)⟩, ⟨59, true, (76251/500000)⟩, ⟨156, true, (290529/1000000)⟩, ⟨247, true, (15301/50000)⟩, ⟨245, true, (93587/250000)⟩, ⟨157, true, (49831/500000)⟩, ⟨279, true, (34951/250000)⟩, ⟨149, true, (1957/20000)⟩, ⟨129, true, (49129/500000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨356, false, (94671/200000)⟩, ⟨358, true, (48913/500000)⟩, ⟨38, true, (24449/250000)⟩, ⟨37, true, (145383/500000)⟩, ⟨36, true, (52383/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨56, false, (1048784285449/2008000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (127908637/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22727163/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 22, 27, 29, 40, 46, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [60, 56, 11], ⟨48, true, (329221/1000000)⟩⟩, ⟨.polynomial 45, [52, 3, 17], ⟨125, true, (387993/1000000)⟩⟩, ⟨.polynomial 46, [53, 19, 6], ⟨259, true, (358403/1000000)⟩⟩, ⟨.polynomial 47, [42, 7, 41], ⟨569, true, (311599/1000000)⟩⟩, ⟨.polynomial 48, [65, 61, 4, 16, 40], ⟨15, true, (28077/200000)⟩⟩, ⟨.polynomial 49, [6, 57, 59, 3, 36], ⟨126, true, (73167/500000)⟩⟩, ⟨.polynomial 5, [60, 3, 59, 58, 37], ⟨269, true, (28369/200000)⟩⟩, ⟨.polynomial 8, [54, 13, 29, 53, 28], ⟨138, true, (24547/200000)⟩⟩]
def state30 : List Endpoint := [⟨138, true, (24547/200000)⟩, ⟨269, true, (28369/200000)⟩, ⟨126, true, (73167/500000)⟩, ⟨15, true, (28077/200000)⟩, ⟨569, true, (311599/1000000)⟩, ⟨259, true, (358403/1000000)⟩, ⟨125, true, (387993/1000000)⟩, ⟨48, true, (329221/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 11, [8, 48, 65, 55, 43], ⟨139, true, (59747/500000)⟩⟩, ⟨.polynomial 50, [55, 29, 15, 4, 1, 68, 46], ⟨168, true, (64067/500000)⟩⟩, ⟨.polynomial 16, [57, 66, 23, 33, 56, 30, 43], ⟨356, true, (9321/50000)⟩⟩, ⟨.polynomial 20, [26, 57, 63, 60, 65, 58, 43], ⟨456, true, (2943/15625)⟩⟩, ⟨.polynomial 21, [66, 57, 62, 61, 26, 58, 44], ⟨467, true, (120021/1000000)⟩⟩, ⟨.polynomial 23, [63, 31, 51, 14, 6, 54, 41], ⟨279, true, (27961/200000)⟩⟩, ⟨.polynomial 51, [29, 24, 56, 16, 11, 55, 43], ⟨157, true, (99673/1000000)⟩⟩, ⟨.polynomial 25, [16, 53, 33, 65, 34, 2, 44], ⟨167, true, (24467/250000)⟩⟩]
def state31 : List Endpoint := [⟨167, true, (24467/250000)⟩, ⟨157, true, (99673/1000000)⟩, ⟨279, true, (27961/200000)⟩, ⟨467, true, (120021/1000000)⟩, ⟨456, true, (2943/15625)⟩, ⟨356, true, (9321/50000)⟩, ⟨168, true, (64067/500000)⟩, ⟨139, true, (59747/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 52, [24, 10, 62], ⟨123, true, (183027/500000)⟩⟩, ⟨.polynomial 32, [71, 69, 5], ⟨245, true, (23397/62500)⟩⟩, ⟨.polynomial 34, [69, 20, 3], ⟨125, true, (97001/250000)⟩⟩, ⟨.polynomial 35, [60, 6, 3], ⟨146, true, (310889/1000000)⟩⟩, ⟨.polynomial 36, [5, 59, 4], ⟨156, true, (290541/1000000)⟩⟩, ⟨.polynomial 37, [17, 55], ⟨59, true, (38127/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 11, 81, 47, 21, 70, 65], ⟨468, true, (143241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 32, 81, 47, 80, 14, 63], ⟨179, true, (95811/1000000)⟩⟩]
def state32 : List Endpoint := [⟨179, true, (95811/1000000)⟩, ⟨468, true, (143241/1000000)⟩, ⟨59, true, (38127/250000)⟩, ⟨156, true, (290541/1000000)⟩, ⟨146, true, (310889/1000000)⟩, ⟨125, true, (97001/250000)⟩, ⟨245, true, (23397/62500)⟩, ⟨123, true, (183027/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [57, 14, 80, 31, 87, 7, 79], ⟨236, true, (31681/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [51, 69, 75, 0, 87, 25, 28], ⟨16, true, (17587/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [57, 14, 78, 80, 27, 7], ⟨126, true, (4573/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 7, 0, 81, 82, 75, 19], ⟨368, true, (19231/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [56, 12, 15, 69, 70, 68, 24], ⟨579, true, (125601/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [56, 67, 34, 16, 30, 2, 48], ⟨127, true, (48833/250000)⟩⟩, ⟨.polynomial 39, [80, 14], ⟨124, true, (348859/500000)⟩⟩, ⟨.polynomial 41, [56, 5, 77], ⟨13, true, (169231/500000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (169231/500000)⟩, ⟨124, true, (348859/500000)⟩, ⟨127, true, (48833/250000)⟩, ⟨579, true, (125601/1000000)⟩, ⟨368, true, (19231/200000)⟩, ⟨126, true, (4573/31250)⟩, ⟨16, true, (17587/125000)⟩, ⟨236, true, (31681/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨13, true, (169231/500000)⟩, ⟨124, true, (348859/500000)⟩, ⟨127, true, (48833/250000)⟩, ⟨579, true, (125601/1000000)⟩, ⟨368, true, (19231/200000)⟩, ⟨126, true, (4573/31250)⟩, ⟨16, true, (17587/125000)⟩, ⟨236, true, (31681/250000)⟩, ⟨179, true, (95811/1000000)⟩, ⟨468, true, (143241/1000000)⟩, ⟨59, true, (38127/250000)⟩, ⟨156, true, (290541/1000000)⟩, ⟨245, true, (23397/62500)⟩, ⟨167, true, (24467/250000)⟩, ⟨279, true, (27961/200000)⟩, ⟨58, true, (694271/1000000)⟩, ⟨356, false, (94671/200000)⟩, ⟨358, true, (48913/500000)⟩, ⟨38, true, (24449/250000)⟩, ⟨36, true, (52383/500000)⟩, ⟨249, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨39, false, (52125441647/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (127908637/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 18, 52, 53, 54, 55, 57, 61, 65, 68, 69, 71, 73, 74, 75, 78, 79, 80, 83, 87, 88, 89, 91, 92, 93, 95] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [36, 33, 9], ⟨48, true, (329241/1000000)⟩⟩, ⟨.polynomial 53, [8, 6, 29], ⟨123, true, (18303/50000)⟩⟩, ⟨.polynomial 46, [33, 16, 5], ⟨259, true, (179203/500000)⟩⟩, ⟨.polynomial 48, [40, 37, 3, 13, 25], ⟨15, true, (35099/250000)⟩⟩, ⟨.polynomial 8, [33, 8, 21, 32, 20], ⟨138, true, (7671/62500)⟩⟩, ⟨.polynomial 50, [33, 20, 9, 1, 0, 40, 28], ⟨168, true, (25627/200000)⟩⟩, ⟨.polynomial 16, [35, 39, 17, 24, 34, 21, 27], ⟨356, true, (186421/1000000)⟩⟩, ⟨.polynomial 51, [19, 15, 33, 9, 4, 32, 27], ⟨157, true, (3987/40000)⟩⟩]
def state34 : List Endpoint := [⟨157, true, (3987/40000)⟩, ⟨356, true, (186421/1000000)⟩, ⟨168, true, (25627/200000)⟩, ⟨138, true, (7671/62500)⟩, ⟨15, true, (35099/250000)⟩, ⟨259, true, (179203/500000)⟩, ⟨123, true, (18303/50000)⟩, ⟨48, true, (329241/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 36, [0, 32, 21], ⟨156, true, (290543/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [32, 2, 44, 28, 8, 39, 36], ⟨468, true, (28649/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [31, 4, 43, 16, 48, 8, 42], ⟨236, true, (5069/40000)⟩⟩, ⟨.polynomial 44, [47, 44, 1], ⟨48, true, (65849/200000)⟩⟩, ⟨.polynomial 53, [1, 17, 40], ⟨123, true, (366061/1000000)⟩⟩, ⟨.polynomial 16, [42, 46, 4, 31, 41, 28, 34], ⟨356, true, (93211/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [37, 0, 49, 33, 2, 44, 41], ⟨468, true, (143247/1000000)⟩⟩, ⟨.polynomial 44, [51, 48, 0], ⟨48, true, (329247/1000000)⟩⟩]
def state35 : List Endpoint := [⟨48, true, (329247/1000000)⟩, ⟨468, true, (143247/1000000)⟩, ⟨356, true, (93211/500000)⟩, ⟨123, true, (366061/1000000)⟩, ⟨48, true, (65849/200000)⟩, ⟨236, true, (5069/40000)⟩, ⟨468, true, (28649/200000)⟩, ⟨156, true, (290543/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-329247/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-366061/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-348859/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (329247/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((329247/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (366061/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((366061/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (348859/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((348859/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(19613/40000)), ((31/251),(112163/250000)), ((135287/250000),(220/251)), ((54869/125000),(220/251)), ((126289/250000),(220/251)), ((552241/1000000),(220/251)), ((59827/200000),(110777/200000)), ((43301/200000),(94251/200000)), ((333/1250),(83581/125000)), ((115879/250000),(156699/200000)), ((4571/6250),1), ((31/251),(484233/1000000)), ((31/251),(478787/1000000)), ((741839/1000000),1)]

def cutGroup0 : List Cut := [⟨0,3,true,(54869/125000)⟩, ⟨1,2,true,(135287/250000)⟩, ⟨2,5,true,(552241/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  exact coordinate_bounds p hbox hs hstate35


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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpmpm
