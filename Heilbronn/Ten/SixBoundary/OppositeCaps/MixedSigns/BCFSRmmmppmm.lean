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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmmpp

/-! The scalar contradiction of the BC/FS route Rmmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmppmm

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-132277464399/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1157777988883/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((10421617779829/276100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((96000003/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-70076203653/5020000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((10605593479829/276100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-8727498899/2750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1323522988883/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((48033763667303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (6,9,3) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨256, false, (84237837781/173252750000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (347/500)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,6) false (84237837781/173252750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 5 6 false
              [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((84237837781/173252750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (142348999/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((142348999/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52345970749/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52345970749/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1039544656743/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1039544656743/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,5,1,7⟩
def clause : Clause := [[(1,[235, 127]), (-1,[123, 257]), (-1,[237, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [[(-1,[235, 567]), (1,[256, 357]), (-1,[257, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [[(-1,[125, 567]), (1,[256, 157]), (-1,[257, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (-1,[156, 23]), (1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 3 4 1 6
def clause : Clause := [[(-1,[134, 256]), (1,[146, 235]), (-1,[136, 245]), (-1,[346, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (1,[137, 245]), (-1,[347, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 4 2 5 6 7
def clause : Clause := [[(1,[256, 347]), (-1,[567, 234]), (-1,[267, 345]), (-1,[257, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (-1,[147, 235]), (-1,[127, 345]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 6 0 4 5 1
def clause : Clause := [[(-1,[45, 136]), (-1,[145, 36]), (-1,[15, 346]), (1,[14, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (-1,[567, 124]), (1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (2,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (2,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,2,5,6,7⟩
def clause : Clause := [[(-1,[235, 367]), (-1,[236, 357]), (1,[237, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(-1,[124, 478]), (1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,2,4,6,7⟩
def clause : Clause := [[(-1,[245, 567]), (1,[256, 457]), (-1,[257, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,2,6,7,8⟩
def clause : Clause := [[(1,[256, 578]), (-1,[257, 568]), (-1,[258, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 6 0 5 1 8
def clause : Clause := [[(-1,[15, 368]), (-1,[158, 36]), (1,[18, 356]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (0,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(-1,[23, 356]), (1,[35, 236]), (-1,[36, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 3 2 5 1 8
def clause : Clause := [[(-1,[125, 38]), (-1,[158, 23]), (1,[128, 35]), (-1,[258, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def terms : SignedPoly := earSupportTerms (0,1,9,5,6) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (1,[46, 237]), (-1,[26, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.supportPent (3,8,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨0,2,5,6,8⟩
def clause : Clause := [[(-1,[25, 68]), (-1,[26, 58]), (1,[28, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(-1,[27, 357]), (-1,[37, 257]), (1,[57, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 3 2 5 1 7
def clause : Clause := [[(-1,[125, 37]), (-1,[157, 23]), (1,[127, 35]), (-1,[257, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 6 0 1 7 8
def clause : Clause := [[(-1,[17, 368]), (-1,[178, 36]), (-1,[78, 136]), (1,[18, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,3,1,7)
def clause : Clause := [[(-1,[123]), (1,[127]), (1,[237]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (1,[367]), (-1,[137]), (1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (-1,[36, 347]), (1,[37, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨3,0,1,7,8⟩
def clause : Clause := [[(-1,[13, 378]), (1,[37, 138]), (-1,[38, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,2,3,5,6⟩
def clause : Clause := [[(-1,[237, 567]), (-1,[257, 367]), (1,[267, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [[(-1,[257, 167]), (-1,[127, 567]), (1,[267, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 6 7 0 5 1 9
def clause : Clause := [[(-1,[15, 679]), (-1,[159, 67]), (-1,[19, 567]), (1,[59, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,3,5,1)
def clause : Clause := [[(1,[35]), (1,[15]), (-1,[13]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨0,2,6,7,8⟩
def clause : Clause := [[(-1,[26, 78]), (-1,[27, 68]), (1,[28, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(-1,[36, 378]), (1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,0,2,3,5⟩
def clause : Clause := [[(-1,[26, 356]), (-1,[36, 256]), (1,[56, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 6 3 1 7 8
def clause : Clause := [[(-1,[137, 68]), (-1,[178, 36]), (-1,[378, 16]), (1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 3 6 0 4 7 8
def clause : Clause := [[(-1,[47, 368]), (-1,[478, 36]), (1,[78, 346]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,3,1,7)
def clause : Clause := [[(-1,[13]), (1,[17]), (1,[37]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,3,5,1)
def clause : Clause := [[(1,[235]), (1,[125]), (-1,[123]), (-1,[135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (1,[35, 347]), (-1,[37, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.2
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C64.terms (by
      have h := p.upper_area.1
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 1 9 5 6 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 45, 39], ⟨356, false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [9, 39, 32], ⟨237, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [58, 52, 57, 53, 14], ⟨15, true, (108087/1000000)⟩⟩, ⟨.polynomial 3, [49, 41, 47, 43, 11], ⟨127, true, (34819/250000)⟩⟩, ⟨.polynomial 4, [60, 37, 57, 40, 20], ⟨358, true, (119151/1000000)⟩⟩, ⟨.polynomial 5, [62, 35, 59, 40, 19], ⟨346, true, (101499/1000000)⟩⟩, ⟨.polynomial 6, [62, 36, 60, 38, 20], ⟨356, true, (159429/1000000)⟩⟩, ⟨.polynomial 7, [42, 32, 40, 34, 9], ⟨148, true, (11843/100000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (11843/100000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨346, true, (101499/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨127, true, (34819/250000)⟩, ⟨15, true, (108087/1000000)⟩, ⟨237, false, (566989/1000000)⟩, ⟨356, false, (380989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 1, 64, 47, 16], ⟨56, true, (145581/500000)⟩⟩, ⟨.polynomial 9, [70, 40, 65, 47, 17], ⟨57, true, (52779/500000)⟩⟩, ⟨.polynomial 10, [57, 31, 48, 3, 14], ⟨357, true, (81619/500000)⟩⟩, ⟨.polynomial 11, [51, 32, 49, 34, 15], ⟨157, true, (4299/40000)⟩⟩, ⟨.polynomial 12, [52, 66, 35, 75, 51, 67, 27], ⟨126, true, (37107/250000)⟩⟩, ⟨.polynomial 13, [68, 52, 43, 74, 67, 53, 21], ⟨16, true, (158159/1000000)⟩⟩, ⟨.polynomial 14, [49, 53, 44, 57, 8, 54, 22], ⟨146, true, (29333/125000)⟩⟩, ⟨.polynomial 15, [50, 53, 39, 62, 49, 55, 20], ⟨137, true, (5957/31250)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (5957/31250)⟩, ⟨146, true, (29333/125000)⟩, ⟨16, true, (158159/1000000)⟩, ⟨126, true, (37107/250000)⟩, ⟨157, true, (4299/40000)⟩, ⟨357, true, (81619/500000)⟩, ⟨57, true, (52779/500000)⟩, ⟨56, true, (145581/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [46, 54, 45, 56, 0, 55, 24], ⟨167, true, (1829/15625)⟩⟩, ⟨.polynomial 17, [38, 65, 54, 53, 55, 11, 21], ⟨347, true, (96403/1000000)⟩⟩, ⟨.polynomial 18, [80, 11, 59, 74, 77, 54, 26], ⟨46, true, (67493/500000)⟩⟩, ⟨.polynomial 19, [61, 8, 43, 66, 15, 55, 20], ⟨247, true, (181263/1000000)⟩⟩, ⟨.polynomial 20, [72, 50, 47, 74, 17, 14, 19], ⟨14, true, (41251/250000)⟩⟩, ⟨.polynomial 21, [12, 45, 42, 0, 11, 6, 21], ⟨67, true, (59719/500000)⟩⟩, ⟨.polynomial 22, [69, 46, 11, 64, 60, 57, 20], ⟨145, true, (16081/50000)⟩⟩, ⟨.polynomial 23, [62, 47, 44, 65, 61, 8, 23], ⟨267, true, (6521/40000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (6521/40000)⟩, ⟨145, true, (16081/50000)⟩, ⟨67, true, (59719/500000)⟩, ⟨14, true, (41251/250000)⟩, ⟨247, true, (181263/1000000)⟩, ⟨46, true, (67493/500000)⟩, ⟨347, true, (96403/1000000)⟩, ⟨167, true, (1829/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [80, 48, 21, 6, 79, 50, 25], ⟨47, true, (115127/1000000)⟩⟩, ⟨.polynomial 25, [79, 6, 19], ⟨34, true, (65897/200000)⟩⟩, ⟨.polynomial 26, [41, 80, 19], ⟨56, false, (312033/500000)⟩⟩, ⟨.polynomial 27, [81, 13, 57], ⟨13, true, (344159/1000000)⟩⟩, ⟨.polynomial 28, [73, 15, 58], ⟨123, true, (83607/250000)⟩⟩, ⟨.polynomial 29, [74, 5, 58], ⟨237, true, (13961/40000)⟩⟩, ⟨.polynomial 30, [10, 68, 56], ⟨245, true, (367263/1000000)⟩⟩, ⟨.polynomial 31, [69, 7, 52], ⟨256, true, (13961/40000)⟩⟩]
def state3 : List Endpoint := [⟨256, true, (13961/40000)⟩, ⟨245, true, (367263/1000000)⟩, ⟨237, true, (13961/40000)⟩, ⟨123, true, (83607/250000)⟩, ⟨13, true, (344159/1000000)⟩, ⟨56, false, (312033/500000)⟩, ⟨34, true, (65897/200000)⟩, ⟨47, true, (115127/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [21, 16, 20], ⟨135, true, (461337/1000000)⟩⟩, ⟨.polynomial 33, [21, 52, 51], ⟨158, true, (11739/40000)⟩⟩, ⟨.polynomial 34, [54, 7], ⟨59, true, (68/625)⟩⟩, ⟨.polynomial 35, [82, 41], ⟨258, true, (199989/500000)⟩⟩, ⟨.polynomial 36, [3], ⟨345, false, (538663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [51, 67, 23, 91, 52, 34], ⟨56, false, (76781/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 2,5, false⟩, [52, 68, 24, 92, 99, 46, 78], ⟨256, false, (478277/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [53, 69, 25, 93, 13, 74], ⟨346, true, (21613/200000)⟩⟩]
def state4 : List Endpoint := [⟨346, true, (21613/200000)⟩, ⟨256, false, (478277/1000000)⟩, ⟨56, false, (76781/125000)⟩, ⟨345, false, (538663/1000000)⟩, ⟨258, true, (199989/500000)⟩, ⟨59, true, (68/625)⟩, ⟨158, true, (11739/40000)⟩, ⟨135, true, (461337/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨346, true, (21613/200000)⟩, ⟨256, false, (478277/1000000)⟩, ⟨56, false, (76781/125000)⟩, ⟨345, false, (538663/1000000)⟩, ⟨258, true, (199989/500000)⟩, ⟨59, true, (68/625)⟩, ⟨158, true, (11739/40000)⟩, ⟨135, true, (461337/1000000)⟩, ⟨256, true, (13961/40000)⟩, ⟨245, true, (367263/1000000)⟩, ⟨237, true, (13961/40000)⟩, ⟨123, true, (83607/250000)⟩, ⟨13, true, (344159/1000000)⟩, ⟨47, true, (115127/1000000)⟩, ⟨267, true, (6521/40000)⟩, ⟨145, true, (16081/50000)⟩, ⟨67, true, (59719/500000)⟩, ⟨247, true, (181263/1000000)⟩, ⟨46, true, (67493/500000)⟩, ⟨167, true, (1829/15625)⟩, ⟨137, true, (5957/31250)⟩, ⟨16, true, (158159/1000000)⟩, ⟨357, true, (81619/500000)⟩, ⟨57, true, (52779/500000)⟩, ⟨148, true, (11843/100000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨15, true, (108087/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 23, 24, 26, 29, 30, 32, 35, 37, 40, 41, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 65, 68, 70, 73, 75, 76, 78, 80, 81, 82, 85, 87, 89, 90, 93, 94, 96, 98, 99, 100, 101, 102, 103] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [39, 50, 21, 63, 64, 7], ⟨356, true, (407/2500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [40, 51, 22, 64, 36, 29], ⟨156, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [4, 47, 18, 25, 64, 27, 51], ⟨378, true, (63123/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,5, true⟩, [36, 2, 11, 61, 71, 67], ⟨56, true, (17821/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [37, 3, 12, 62, 71, 16, 30], ⟨16, true, (2641/12500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,1, true⟩, [38, 4, 13, 63, 16, 60], ⟨126, true, (189953/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [39, 5, 14, 64, 39], ⟨356, false, (77741/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [40, 29, 61, 17, 75, 71], ⟨57, true, (24109/200000)⟩⟩]
def state5 : List Endpoint := [⟨57, true, (24109/200000)⟩, ⟨356, false, (77741/250000)⟩, ⟨126, true, (189953/1000000)⟩, ⟨16, true, (2641/12500)⟩, ⟨56, true, (17821/50000)⟩, ⟨378, true, (63123/500000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨356, true, (407/2500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [41, 30, 62, 18, 63, 15], ⟨157, true, (23661/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [41, 59, 3, 67, 18, 62, 24], ⟨456, true, (18577/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [42, 60, 4, 68, 14, 35, 16], ⟨568, true, (91643/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,6, true⟩, [12, 56, 25, 65, 77, 13], ⟨67, false, (178643/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [13, 57, 26, 66, 42, 68], ⟨247, false, (403579/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,5, false⟩, [14, 58, 27, 67, 72, 12], ⟨357, true, (166603/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [15, 59, 28, 68, 23, 4], ⟨457, true, (6721/62500)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [16, 60, 29, 69, 19, 4], ⟨578, true, (56707/500000)⟩⟩]
def state6 : List Endpoint := [⟨578, true, (56707/500000)⟩, ⟨457, true, (6721/62500)⟩, ⟨357, true, (166603/1000000)⟩, ⟨247, false, (403579/1000000)⟩, ⟨67, false, (178643/500000)⟩, ⟨568, true, (91643/500000)⟩, ⟨456, true, (18577/100000)⟩, ⟨157, true, (23661/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [44, 7, 36, 2, 67, 64, 40], ⟨478, true, (97833/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [44, 8, 64, 2, 35, 13, 12], ⟨67, true, (93087/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [45, 9, 65, 3, 18, 17, 68], ⟨367, true, (53853/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [17, 38, 64, 10, 72, 71, 19], ⟨347, true, (76481/500000)⟩⟩, ⟨.polynomial 37, [84, 58], ⟨58, true, (389011/1000000)⟩⟩, ⟨.polynomial 38, [80, 52], ⟨258, true, (460923/1000000)⟩⟩, ⟨.polynomial 39, [85, 40, 22], ⟨34, true, (336051/1000000)⟩⟩, ⟨.polynomial 40, [86, 18, 73], ⟨13, true, (2483/6250)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (2483/6250)⟩, ⟨34, true, (336051/1000000)⟩, ⟨258, true, (460923/1000000)⟩, ⟨58, true, (389011/1000000)⟩, ⟨347, true, (76481/500000)⟩, ⟨367, true, (53853/500000)⟩, ⟨67, true, (93087/500000)⟩, ⟨478, true, (97833/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [37, 16, 9], ⟨45, true, (42901/125000)⟩⟩, ⟨.polynomial 42, [83, 81, 25], ⟨234, true, (58813/200000)⟩⟩, ⟨.polynomial 1, [59, 80, 12], ⟨237, false, (246693/500000)⟩⟩, ⟨.polynomial 43, [85, 21, 77], ⟨123, true, (375953/1000000)⟩⟩, ⟨.polynomial 44, [86, 42, 9], ⟨237, true, (363731/1000000)⟩⟩, ⟨.polynomial 45, [46, 83, 14], ⟨245, true, (381799/1000000)⟩⟩, ⟨.polynomial 46, [16, 50, 21], ⟨135, true, (118883/250000)⟩⟩, ⟨.polynomial 47, [22, 76, 50], ⟨156, true, (328361/1000000)⟩⟩]
def state8 : List Endpoint := [⟨156, true, (328361/1000000)⟩, ⟨135, true, (118883/250000)⟩, ⟨245, true, (381799/1000000)⟩, ⟨237, true, (363731/1000000)⟩, ⟨123, true, (375953/1000000)⟩, ⟨237, false, (246693/500000)⟩, ⟨234, true, (58813/200000)⟩, ⟨45, true, (42901/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨156, true, (328361/1000000)⟩, ⟨135, true, (118883/250000)⟩, ⟨245, true, (381799/1000000)⟩, ⟨237, true, (363731/1000000)⟩, ⟨123, true, (375953/1000000)⟩, ⟨237, false, (246693/500000)⟩, ⟨234, true, (58813/200000)⟩, ⟨45, true, (42901/125000)⟩, ⟨13, true, (2483/6250)⟩, ⟨34, true, (336051/1000000)⟩, ⟨258, true, (460923/1000000)⟩, ⟨58, true, (389011/1000000)⟩, ⟨347, true, (76481/500000)⟩, ⟨367, true, (53853/500000)⟩, ⟨67, true, (93087/500000)⟩, ⟨478, true, (97833/1000000)⟩, ⟨578, true, (56707/500000)⟩, ⟨357, true, (166603/1000000)⟩, ⟨247, false, (403579/1000000)⟩, ⟨67, false, (178643/500000)⟩, ⟨568, true, (91643/500000)⟩, ⟨456, true, (18577/100000)⟩, ⟨157, true, (23661/200000)⟩, ⟨356, false, (77741/250000)⟩, ⟨378, true, (63123/500000)⟩, ⟨256, false, (478277/1000000)⟩, ⟨345, false, (538663/1000000)⟩, ⟨59, true, (68/625)⟩, ⟨256, true, (13961/40000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 29, 33, 35, 37, 40, 57, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [22, 16, 44], ⟨158, true, (324719/1000000)⟩⟩, ⟨.polynomial 2, [65, 62, 9, 28, 40], ⟨15, true, (5149/40000)⟩⟩, ⟨.polynomial 3, [6, 56, 5, 57, 37], ⟨127, true, (183083/1000000)⟩⟩, ⟨.polynomial 5, [12, 54, 66, 56, 43], ⟨346, true, (10899/100000)⟩⟩, ⟨.polynomial 49, [63, 17, 62, 21, 9], ⟨356, true, (182903/1000000)⟩⟩, ⟨.polynomial 50, [14, 54, 12, 57, 31], ⟨48, true, (117273/1000000)⟩⟩, ⟨.polynomial 51, [12, 55, 8, 58, 32], ⟨248, true, (116687/1000000)⟩⟩, ⟨.polynomial 52, [64, 22, 0, 55, 25], ⟨148, true, (70717/500000)⟩⟩]
def state9 : List Endpoint := [⟨148, true, (70717/500000)⟩, ⟨248, true, (116687/1000000)⟩, ⟨48, true, (117273/1000000)⟩, ⟨356, true, (182903/1000000)⟩, ⟨346, true, (10899/100000)⟩, ⟨127, true, (183083/1000000)⟩, ⟨15, true, (5149/40000)⟩, ⟨158, true, (324719/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 9, [76, 25, 72, 62, 43], ⟨57, true, (121263/1000000)⟩⟩, ⟨.polynomial 53, [68, 58, 11, 38, 41], ⟨345, true, (131097/1000000)⟩⟩, ⟨.polynomial 54, [65, 27, 64, 11, 45], ⟨157, true, (121323/1000000)⟩⟩, ⟨.polynomial 10, [70, 57, 65, 6, 36], ⟨357, true, (10657/62500)⟩⟩, ⟨.polynomial 55, [14, 58, 66, 33, 37], ⟨457, true, (55181/500000)⟩⟩, ⟨.polynomial 56, [67, 33, 23, 59, 38], ⟨578, true, (25053/200000)⟩⟩, ⟨.polynomial 12, [69, 77, 14, 84, 42, 22, 55], ⟨126, true, (44611/200000)⟩⟩, ⟨.polynomial 13, [23, 43, 66, 83, 78, 70, 50], ⟨16, true, (23893/100000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (23893/100000)⟩, ⟨126, true, (44611/200000)⟩, ⟨578, true, (25053/200000)⟩, ⟨457, true, (55181/500000)⟩, ⟨357, true, (10657/62500)⟩, ⟨157, true, (121323/1000000)⟩, ⟨345, true, (131097/1000000)⟩, ⟨57, true, (121263/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 14, [69, 44, 67, 18, 12, 71, 51], ⟨146, true, (290853/1000000)⟩⟩, ⟨.polynomial 15, [70, 71, 65, 76, 29, 72, 50], ⟨137, true, (215207/1000000)⟩⟩, ⟨.polynomial 16, [69, 72, 31, 73, 0, 46, 53], ⟨167, true, (151703/1000000)⟩⟩, ⟨.polynomial 57, [67, 29, 34, 74, 11, 73, 52], ⟨178, true, (121297/1000000)⟩⟩, ⟨.polynomial 18, [89, 15, 76, 84, 86, 10, 55], ⟨46, true, (140933/1000000)⟩⟩, ⟨.polynomial 19, [78, 9, 69, 80, 18, 11, 52], ⟨247, true, (192943/1000000)⟩⟩, ⟨.polynomial 58, [20, 72, 21, 85, 33, 73, 45], ⟨18, true, (251953/1000000)⟩⟩, ⟨.polynomial 22, [82, 71, 11, 80, 77, 76, 28], ⟨145, true, (75313/200000)⟩⟩]
def state11 : List Endpoint := [⟨145, true, (75313/200000)⟩, ⟨18, true, (251953/1000000)⟩, ⟨247, true, (192943/1000000)⟩, ⟨46, true, (140933/1000000)⟩, ⟨178, true, (121297/1000000)⟩, ⟨167, true, (151703/1000000)⟩, ⟨137, true, (215207/1000000)⟩, ⟨146, true, (290853/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [52, 72, 70, 81, 78, 7, 54], ⟨267, true, (183889/1000000)⟩⟩, ⟨.polynomial 24, [89, 73, 23, 37, 33, 12, 56], ⟨47, true, (146123/1000000)⟩⟩, ⟨.polynomial 59, [90, 6, 24, 50, 34, 12, 57], ⟨78, true, (1071/6250)⟩⟩, ⟨.polynomial 25, [90, 6, 23], ⟨34, true, (342923/1000000)⟩⟩, ⟨.polynomial 26, [69, 91, 23], ⟨56, false, (37537/62500)⟩⟩, ⟨.polynomial 27, [92, 13, 80], ⟨13, true, (42493/100000)⟩⟩, ⟨.polynomial 60, [21, 44, 76], ⟨56, true, (400437/1000000)⟩⟩, ⟨.polynomial 61, [22, 4, 17], ⟨58, true, (13059/31250)⟩⟩]
def state12 : List Endpoint := [⟨58, true, (13059/31250)⟩, ⟨56, true, (400437/1000000)⟩, ⟨13, true, (42493/100000)⟩, ⟨56, false, (37537/62500)⟩, ⟨34, true, (342923/1000000)⟩, ⟨78, true, (1071/6250)⟩, ⟨47, true, (146123/1000000)⟩, ⟨267, true, (183889/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨58, true, (13059/31250)⟩, ⟨56, true, (400437/1000000)⟩, ⟨13, true, (42493/100000)⟩, ⟨56, false, (37537/62500)⟩, ⟨34, true, (342923/1000000)⟩, ⟨47, true, (146123/1000000)⟩, ⟨267, true, (183889/1000000)⟩, ⟨145, true, (75313/200000)⟩, ⟨18, true, (251953/1000000)⟩, ⟨247, true, (192943/1000000)⟩, ⟨46, true, (140933/1000000)⟩, ⟨178, true, (121297/1000000)⟩, ⟨167, true, (151703/1000000)⟩, ⟨137, true, (215207/1000000)⟩, ⟨16, true, (23893/100000)⟩, ⟨126, true, (44611/200000)⟩, ⟨578, true, (25053/200000)⟩, ⟨457, true, (55181/500000)⟩, ⟨357, true, (10657/62500)⟩, ⟨157, true, (121323/1000000)⟩, ⟨345, true, (131097/1000000)⟩, ⟨57, true, (121263/1000000)⟩, ⟨148, true, (70717/500000)⟩, ⟨48, true, (117273/1000000)⟩, ⟨356, true, (182903/1000000)⟩, ⟨15, true, (5149/40000)⟩, ⟨258, true, (460923/1000000)⟩, ⟨367, true, (53853/500000)⟩, ⟨67, true, (93087/500000)⟩, ⟨67, false, (178643/500000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 30, 42, 45, 46, 51, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [34, 52, 18], ⟨237, false, (489477/1000000)⟩⟩, ⟨.polynomial 28, [57, 16, 50], ⟨123, true, (81811/200000)⟩⟩, ⟨.polynomial 29, [58, 8, 29], ⟨237, true, (76919/200000)⟩⟩, ⟨.polynomial 30, [12, 55, 20], ⟨245, true, (79261/200000)⟩⟩, ⟨.polynomial 31, [56, 10, 48], ⟨256, true, (369889/1000000)⟩⟩, ⟨.polynomial 32, [23, 18, 24], ⟨135, true, (253521/500000)⟩⟩, ⟨.polynomial 33, [25, 22, 17], ⟨158, true, (73577/200000)⟩⟩, ⟨.polynomial 34, [50, 10], ⟨59, true, (57601/500000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (57601/500000)⟩, ⟨158, true, (73577/200000)⟩, ⟨135, true, (253521/500000)⟩, ⟨256, true, (369889/1000000)⟩, ⟨245, true, (79261/200000)⟩, ⟨237, true, (76919/200000)⟩, ⟨123, true, (81811/200000)⟩, ⟨237, false, (489477/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 63, [22, 37], ⟨17, true, (77741/500000)⟩⟩, ⟨.polynomial 64, [16], ⟨134, false, (124687/200000)⟩⟩, ⟨.polynomial 36, [30], ⟨135, false, (868903/1000000)⟩⟩, ⟨.polynomial 36, [5], ⟨345, false, (246479/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [52, 36, 13, 73, 80, 69], ⟨236, true, (93043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [52, 62, 27, 74, 17, 64], ⟨346, true, (54979/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [53, 63, 28, 75, 50, 3], ⟨156, false, (717027/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [18, 59, 43, 36, 75, 45, 63], ⟨378, true, (129907/1000000)⟩⟩]
def state14 : List Endpoint := [⟨378, true, (129907/1000000)⟩, ⟨156, false, (717027/1000000)⟩, ⟨346, true, (54979/500000)⟩, ⟨236, true, (93043/1000000)⟩, ⟨345, false, (246479/500000)⟩, ⟨135, false, (868903/1000000)⟩, ⟨134, false, (124687/200000)⟩, ⟨17, true, (77741/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [50, 40, 11, 3, 81, 18, 41], ⟨16, true, (260467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,5, false⟩, [51, 41, 12, 4, 51], ⟨256, false, (477043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,1, true⟩, [52, 42, 13, 5, 16, 71], ⟨126, true, (117947/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [53, 43, 14, 6, 53], ⟨356, false, (290057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [54, 38, 72, 17, 88, 60], ⟨37, false, (548701/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [55, 39, 73, 18, 87, 83], ⟨57, true, (122097/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [56, 40, 74, 19, 75, 16], ⟨157, true, (126683/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [56, 72, 4, 10, 19, 43, 30], ⟨456, true, (203073/1000000)⟩⟩]
def state15 : List Endpoint := [⟨456, true, (203073/1000000)⟩, ⟨157, true, (126683/1000000)⟩, ⟨57, true, (122097/1000000)⟩, ⟨37, false, (548701/1000000)⟩, ⟨356, false, (290057/1000000)⟩, ⟨126, true, (117947/500000)⟩, ⟨256, false, (477043/1000000)⟩, ⟨16, true, (260467/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [57, 73, 5, 11, 50, 54, 17], ⟨568, true, (25297/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, false⟩, [24, 52, 31, 12, 82, 43], ⟨356, true, (185121/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,8, true⟩, [8, 70, 32, 78, 89, 61, 84], ⟨78, false, (498487/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,5, false⟩, [9, 71, 33, 79, 84, 1], ⟨357, true, (34277/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,1, false⟩, [10, 72, 34, 80, 26, 17, 77], ⟨137, false, (5403/12500)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [11, 73, 35, 81, 25, 5], ⟨457, true, (116849/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [12, 74, 36, 82, 56, 5], ⟨578, true, (12931/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [20, 8, 44, 3, 81, 78, 53], ⟨478, true, (102553/1000000)⟩⟩]
def state16 : List Endpoint := [⟨478, true, (102553/1000000)⟩, ⟨578, true, (12931/100000)⟩, ⟨457, true, (116849/1000000)⟩, ⟨137, false, (5403/12500)⟩, ⟨357, true, (34277/200000)⟩, ⟨78, false, (498487/1000000)⟩, ⟨356, true, (185121/1000000)⟩, ⟨568, true, (25297/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [63, 9, 78, 2, 36, 94, 34], ⟨37, true, (52249/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [64, 10, 79, 3, 43, 34, 16], ⟨67, true, (104329/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [65, 11, 80, 4, 57, 34, 42], ⟨78, true, (9747/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [66, 12, 81, 5, 21, 9, 84], ⟨367, true, (112047/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [21, 48, 80, 13, 56, 87, 22], ⟨347, true, (78451/500000)⟩⟩, ⟨.polynomial 39, [98, 47, 23], ⟨34, true, (343891/1000000)⟩⟩, ⟨.polynomial 65, [5, 16, 10], ⟨35, true, (355737/500000)⟩⟩, ⟨.polynomial 40, [100, 22, 88], ⟨13, true, (446467/1000000)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (446467/1000000)⟩, ⟨35, true, (355737/500000)⟩, ⟨34, true, (343891/1000000)⟩, ⟨347, true, (78451/500000)⟩, ⟨367, true, (112047/1000000)⟩, ⟨78, true, (9747/50000)⟩, ⟨67, true, (104329/500000)⟩, ⟨37, true, (52249/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨13, true, (446467/1000000)⟩, ⟨35, true, (355737/500000)⟩, ⟨34, true, (343891/1000000)⟩, ⟨347, true, (78451/500000)⟩, ⟨367, true, (112047/1000000)⟩, ⟨78, true, (9747/50000)⟩, ⟨67, true, (104329/500000)⟩, ⟨37, true, (52249/125000)⟩, ⟨478, true, (102553/1000000)⟩, ⟨578, true, (12931/100000)⟩, ⟨457, true, (116849/1000000)⟩, ⟨137, false, (5403/12500)⟩, ⟨357, true, (34277/200000)⟩, ⟨78, false, (498487/1000000)⟩, ⟨356, true, (185121/1000000)⟩, ⟨568, true, (25297/125000)⟩, ⟨456, true, (203073/1000000)⟩, ⟨157, true, (126683/1000000)⟩, ⟨57, true, (122097/1000000)⟩, ⟨37, false, (548701/1000000)⟩, ⟨356, false, (290057/1000000)⟩, ⟨126, true, (117947/500000)⟩, ⟨378, true, (129907/1000000)⟩, ⟨346, true, (54979/500000)⟩, ⟨236, true, (93043/1000000)⟩, ⟨345, false, (246479/500000)⟩, ⟨135, false, (868903/1000000)⟩, ⟨134, false, (124687/200000)⟩, ⟨17, true, (77741/500000)⟩, ⟨59, true, (57601/500000)⟩, ⟨256, true, (369889/1000000)⟩, ⟨47, true, (146123/1000000)⟩, ⟨267, true, (183889/1000000)⟩, ⟨145, true, (75313/200000)⟩, ⟨247, true, (192943/1000000)⟩, ⟨178, true, (121297/1000000)⟩, ⟨167, true, (151703/1000000)⟩, ⟨137, true, (215207/1000000)⟩, ⟨345, true, (131097/1000000)⟩, ⟨148, true, (70717/500000)⟩, ⟨258, true, (460923/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28, 29, 30, 31, 32, 35, 45, 46, 47, 49, 51, 52, 53, 60, 62, 66, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 66, [19, 69, 4], ⟨67, false, (171827/500000)⟩⟩, ⟨.polynomial 41, [32, 19, 11], ⟨45, true, (385069/1000000)⟩⟩, ⟨.polynomial 67, [20, 7, 11], ⟨58, true, (446347/1000000)⟩⟩, ⟨.polynomial 42, [27, 66, 26], ⟨234, true, (296001/1000000)⟩⟩, ⟨.polynomial 0, [48, 28, 18], ⟨256, false, (18993/40000)⟩⟩, ⟨.polynomial 1, [49, 66, 17], ⟨237, false, (122151/250000)⟩⟩, ⟨.polynomial 43, [30, 27, 64], ⟨123, true, (421937/1000000)⟩⟩, ⟨.polynomial 44, [31, 39, 11], ⟨237, true, (388979/1000000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (388979/1000000)⟩, ⟨123, true, (421937/1000000)⟩, ⟨237, false, (122151/250000)⟩, ⟨256, false, (18993/40000)⟩, ⟨234, true, (296001/1000000)⟩, ⟨58, true, (446347/1000000)⟩, ⟨45, true, (385069/1000000)⟩, ⟨67, false, (171827/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 45, [42, 69, 18], ⟨245, true, (50349/125000)⟩⟩, ⟨.polynomial 46, [21, 46, 26], ⟨135, true, (20531/40000)⟩⟩, ⟨.polynomial 47, [27, 63, 46], ⟨156, true, (185693/500000)⟩⟩, ⟨.polynomial 48, [28, 20, 46], ⟨158, true, (37729/100000)⟩⟩, ⟨.polynomial 68, [86, 9, 84, 80, 62], ⟨28, true, (98503/1000000)⟩⟩, ⟨.polynomial 2, [14, 80, 13, 42, 61], ⟨15, true, (17559/125000)⟩⟩, ⟨.polynomial 3, [7, 75, 6, 76, 58], ⟨127, true, (24781/125000)⟩⟩, ⟨.polynomial 69, [89, 29, 84, 80, 65], ⟨236, true, (46639/500000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (46639/500000)⟩, ⟨127, true, (24781/125000)⟩, ⟨15, true, (17559/125000)⟩, ⟨28, true, (98503/1000000)⟩, ⟨158, true, (37729/100000)⟩, ⟨156, true, (185693/500000)⟩, ⟨135, true, (20531/40000)⟩, ⟨245, true, (50349/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 4, [17, 75, 84, 54, 67], ⟨358, true, (15457/125000)⟩⟩, ⟨.polynomial 5, [19, 75, 86, 77, 66], ⟨346, true, (22019/200000)⟩⟩, ⟨.polynomial 70, [18, 1, 86, 8, 68], ⟨138, true, (22637/100000)⟩⟩, ⟨.polynomial 49, [84, 23, 3, 31, 13], ⟨356, true, (191867/1000000)⟩⟩, ⟨.polynomial 71, [58, 1, 79, 10, 47], ⟨358, true, (15521/125000)⟩⟩, ⟨.polynomial 50, [23, 77, 19, 80, 46], ⟨48, true, (137523/1000000)⟩⟩, ⟨.polynomial 72, [18, 61, 86, 81, 49], ⟨248, true, (137639/1000000)⟩⟩, ⟨.polynomial 7, [83, 79, 82, 56, 48], ⟨148, true, (153563/1000000)⟩⟩]
def state20 : List Endpoint := [⟨148, true, (153563/1000000)⟩, ⟨248, true, (137639/1000000)⟩, ⟨48, true, (137523/1000000)⟩, ⟨358, true, (15521/125000)⟩, ⟨356, true, (191867/1000000)⟩, ⟨138, true, (22637/100000)⟩, ⟨346, true, (22019/200000)⟩, ⟨358, true, (15457/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 9, [96, 36, 25, 85, 68], ⟨57, true, (62221/500000)⟩⟩, ⟨.polynomial 10, [90, 78, 86, 5, 20], ⟨357, true, (173507/1000000)⟩⟩, ⟨.polynomial 55, [17, 79, 87, 42, 21], ⟨457, true, (23733/200000)⟩⟩, ⟨.polynomial 11, [89, 80, 88, 16, 22], ⟨157, true, (128147/1000000)⟩⟩, ⟨.polynomial 56, [89, 43, 68, 81, 23], ⟨578, true, (64957/500000)⟩⟩, ⟨.polynomial 73, [36, 84, 57, 32, 40], ⟨47, true, (146373/1000000)⟩⟩, ⟨.polynomial 12, [92, 99, 19, 104, 60, 30, 80], ⟨126, true, (51567/200000)⟩⟩, ⟨.polynomial 74, [93, 99, 19, 105, 71, 31, 81], ⟨128, true, (5701/15625)⟩⟩]
def state21 : List Endpoint := [⟨128, true, (5701/15625)⟩, ⟨126, true, (51567/200000)⟩, ⟨47, true, (146373/1000000)⟩, ⟨578, true, (64957/500000)⟩, ⟨157, true, (128147/1000000)⟩, ⟨457, true, (23733/200000)⟩, ⟨357, true, (173507/1000000)⟩, ⟨57, true, (62221/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨128, true, (5701/15625)⟩, ⟨126, true, (51567/200000)⟩, ⟨47, true, (146373/1000000)⟩, ⟨578, true, (64957/500000)⟩, ⟨157, true, (128147/1000000)⟩, ⟨457, true, (23733/200000)⟩, ⟨357, true, (173507/1000000)⟩, ⟨57, true, (62221/500000)⟩, ⟨148, true, (153563/1000000)⟩, ⟨248, true, (137639/1000000)⟩, ⟨48, true, (137523/1000000)⟩, ⟨358, true, (15521/125000)⟩, ⟨356, true, (191867/1000000)⟩, ⟨346, true, (22019/200000)⟩, ⟨236, true, (46639/500000)⟩, ⟨127, true, (24781/125000)⟩, ⟨15, true, (17559/125000)⟩, ⟨28, true, (98503/1000000)⟩, ⟨158, true, (37729/100000)⟩, ⟨245, true, (50349/125000)⟩, ⟨237, false, (122151/250000)⟩, ⟨58, true, (446347/1000000)⟩, ⟨45, true, (385069/1000000)⟩, ⟨67, false, (171827/500000)⟩, ⟨13, true, (446467/1000000)⟩, ⟨35, true, (355737/500000)⟩, ⟨347, true, (78451/500000)⟩, ⟨367, true, (112047/1000000)⟩, ⟨67, true, (104329/500000)⟩, ⟨37, true, (52249/125000)⟩, ⟨478, true, (102553/1000000)⟩, ⟨78, false, (498487/1000000)⟩, ⟨456, true, (203073/1000000)⟩, ⟨356, false, (290057/1000000)⟩, ⟨378, true, (129907/1000000)⟩, ⟨135, false, (868903/1000000)⟩, ⟨134, false, (124687/200000)⟩, ⟨256, true, (369889/1000000)⟩, ⟨145, true, (75313/200000)⟩, ⟨258, true, (460923/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 23, 26, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 45, 48, 52, 54, 58, 59, 62, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 75, [55, 29, 11, 2, 58, 7, 31], ⟨345, true, (68829/500000)⟩⟩, ⟨.polynomial 13, [25, 38, 58, 72, 69, 62, 44], ⟨16, true, (2741/10000)⟩⟩, ⟨.polynomial 14, [61, 39, 59, 21, 15, 63, 45], ⟨146, true, (305981/1000000)⟩⟩, ⟨.polynomial 15, [62, 63, 57, 67, 29, 64, 44], ⟨137, true, (216823/1000000)⟩⟩, ⟨.polynomial 16, [61, 64, 31, 65, 0, 41, 47], ⟨167, true, (16009/100000)⟩⟩, ⟨.polynomial 57, [59, 44, 35, 66, 13, 65, 46], ⟨178, true, (124867/1000000)⟩⟩, ⟨.polynomial 19, [69, 12, 60, 70, 21, 5, 41], ⟨247, true, (200043/1000000)⟩⟩, ⟨.polynomial 76, [79, 64, 69, 31, 76, 66, 49], ⟨46, true, (147189/1000000)⟩⟩]
def state22 : List Endpoint := [⟨46, true, (147189/1000000)⟩, ⟨247, true, (200043/1000000)⟩, ⟨178, true, (124867/1000000)⟩, ⟨167, true, (16009/100000)⟩, ⟨137, true, (216823/1000000)⟩, ⟨146, true, (305981/1000000)⟩, ⟨16, true, (2741/10000)⟩, ⟨345, true, (68829/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [30, 65, 46, 76, 24, 21, 41], ⟨14, true, (148759/500000)⟩⟩, ⟨.polynomial 58, [25, 65, 27, 77, 30, 66, 42], ⟨18, true, (309119/1000000)⟩⟩, ⟨.polynomial 77, [39, 18, 44, 1, 77, 64, 46], ⟨78, true, (51643/250000)⟩⟩, ⟨.polynomial 22, [75, 65, 17, 74, 71, 70, 31], ⟨145, true, (383147/1000000)⟩⟩, ⟨.polynomial 23, [49, 66, 64, 75, 72, 9, 52], ⟨267, true, (189839/1000000)⟩⟩, ⟨.polynomial 24, [38, 67, 29, 39, 37, 18, 48], ⟨47, true, (162489/1000000)⟩⟩, ⟨.polynomial 25, [82, 6, 27], ⟨34, true, (87571/250000)⟩⟩, ⟨.polynomial 26, [64, 83, 27], ⟨56, false, (147907/250000)⟩⟩]
def state23 : List Endpoint := [⟨56, false, (147907/250000)⟩, ⟨34, true, (87571/250000)⟩, ⟨47, true, (162489/1000000)⟩, ⟨267, true, (189839/1000000)⟩, ⟨145, true, (383147/1000000)⟩, ⟨78, true, (51643/250000)⟩, ⟨18, true, (309119/1000000)⟩, ⟨14, true, (148759/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 78, [45, 23, 22], ⟨35, true, (715941/1000000)⟩⟩, ⟨.polynomial 27, [85, 15, 74], ⟨13, true, (4601/10000)⟩⟩, ⟨.polynomial 60, [25, 46, 70], ⟨56, true, (4261/10000)⟩⟩, ⟨.polynomial 61, [26, 8, 22], ⟨58, true, (7202/15625)⟩⟩, ⟨.polynomial 79, [34, 82, 33], ⟨234, true, (296373/1000000)⟩⟩, ⟨.polynomial 80, [64, 35, 58], ⟨356, false, (144911/500000)⟩⟩, ⟨.polynomial 62, [65, 82, 28], ⟨237, false, (243241/500000)⟩⟩, ⟨.polynomial 28, [37, 24, 80], ⟨123, true, (444113/1000000)⟩⟩]
def state24 : List Endpoint := [⟨123, true, (444113/1000000)⟩, ⟨237, false, (243241/500000)⟩, ⟨356, false, (144911/500000)⟩, ⟨234, true, (296373/1000000)⟩, ⟨58, true, (7202/15625)⟩, ⟨56, true, (4261/10000)⟩, ⟨13, true, (4601/10000)⟩, ⟨35, true, (715941/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 29, [38, 11, 51], ⟨237, true, (98791/250000)⟩⟩, ⟨.polynomial 30, [18, 85, 30], ⟨245, true, (102927/250000)⟩⟩, ⟨.polynomial 31, [86, 13, 78], ⟨256, true, (375839/1000000)⟩⟩, ⟨.polynomial 32, [33, 23, 31], ⟨135, true, (518477/1000000)⟩⟩, ⟨.polynomial 81, [32, 80, 23], ⟨156, true, (381237/1000000)⟩⟩, ⟨.polynomial 33, [33, 32, 23], ⟨158, true, (23933/62500)⟩⟩, ⟨.polynomial 63, [28, 53], ⟨17, true, (91011/500000)⟩⟩, ⟨.polynomial 82, [63, 9], ⟨345, true, (145541/1000000)⟩⟩]
def state25 : List Endpoint := [⟨345, true, (145541/1000000)⟩, ⟨17, true, (91011/500000)⟩, ⟨158, true, (23933/62500)⟩, ⟨156, true, (381237/1000000)⟩, ⟨135, true, (518477/1000000)⟩, ⟨256, true, (375839/1000000)⟩, ⟨245, true, (102927/250000)⟩, ⟨237, true, (98791/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨345, true, (145541/1000000)⟩, ⟨17, true, (91011/500000)⟩, ⟨158, true, (23933/62500)⟩, ⟨156, true, (381237/1000000)⟩, ⟨135, true, (518477/1000000)⟩, ⟨256, true, (375839/1000000)⟩, ⟨245, true, (102927/250000)⟩, ⟨237, true, (98791/250000)⟩, ⟨123, true, (444113/1000000)⟩, ⟨237, false, (243241/500000)⟩, ⟨234, true, (296373/1000000)⟩, ⟨58, true, (7202/15625)⟩, ⟨56, true, (4261/10000)⟩, ⟨13, true, (4601/10000)⟩, ⟨35, true, (715941/1000000)⟩, ⟨56, false, (147907/250000)⟩, ⟨34, true, (87571/250000)⟩, ⟨47, true, (162489/1000000)⟩, ⟨267, true, (189839/1000000)⟩, ⟨145, true, (383147/1000000)⟩, ⟨18, true, (309119/1000000)⟩, ⟨46, true, (147189/1000000)⟩, ⟨247, true, (200043/1000000)⟩, ⟨178, true, (124867/1000000)⟩, ⟨167, true, (16009/100000)⟩, ⟨137, true, (216823/1000000)⟩, ⟨16, true, (2741/10000)⟩, ⟨128, true, (5701/15625)⟩, ⟨126, true, (51567/200000)⟩, ⟨357, true, (173507/1000000)⟩, ⟨148, true, (153563/1000000)⟩, ⟨248, true, (137639/1000000)⟩, ⟨48, true, (137523/1000000)⟩, ⟨358, true, (15521/125000)⟩, ⟨356, true, (191867/1000000)⟩, ⟨15, true, (17559/125000)⟩, ⟨28, true, (98503/1000000)⟩, ⟨367, true, (112047/1000000)⟩, ⟨258, true, (460923/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 30, 32, 33, 38, 40, 41, 42, 43, 44, 48, 49, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 64, [19], ⟨134, false, (616853/1000000)⟩⟩, ⟨.polynomial 36, [1], ⟨135, false, (854459/1000000)⟩⟩, ⟨.polynomial 36, [6], ⟨345, false, (481523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [51, 37, 15, 70, 75, 66], ⟨236, true, (46997/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [51, 60, 30, 71, 20, 62], ⟨346, true, (27749/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [47, 39, 10, 1, 74, 18, 40], ⟨16, true, (70539/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,5, false⟩, [48, 40, 11, 2, 48], ⟨256, false, (58391/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [49, 41, 12, 3, 49], ⟨356, false, (70789/250000)⟩⟩]
def state26 : List Endpoint := [⟨356, false, (70789/250000)⟩, ⟨256, false, (58391/125000)⟩, ⟨16, true, (70539/250000)⟩, ⟨346, true, (27749/250000)⟩, ⟨236, true, (46997/500000)⟩, ⟨345, false, (481523/1000000)⟩, ⟨135, false, (854459/1000000)⟩, ⟨134, false, (616853/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [50, 37, 67, 15, 80, 56], ⟨37, false, (108969/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [51, 38, 68, 16, 79, 23], ⟨57, true, (62723/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [51, 66, 38, 6, 16, 10, 29], ⟨456, true, (108443/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [52, 67, 39, 7, 49, 44, 13], ⟨568, true, (26059/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, false⟩, [21, 49, 30, 8, 75, 41], ⟨356, true, (96683/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,6, true⟩, [6, 64, 31, 72, 81, 28], ⟨67, false, (16877/50000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,8, true⟩, [7, 65, 32, 73, 50, 57, 78], ⟨78, false, (61171/125000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [8, 66, 33, 74, 55, 76], ⟨247, false, (396743/1000000)⟩⟩]
def state27 : List Endpoint := [⟨247, false, (396743/1000000)⟩, ⟨78, false, (61171/125000)⟩, ⟨67, false, (16877/50000)⟩, ⟨356, true, (96683/500000)⟩, ⟨568, true, (26059/125000)⟩, ⟨456, true, (108443/500000)⟩, ⟨57, true, (62723/500000)⟩, ⟨37, false, (108969/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 3,4, false⟩, [9, 67, 34, 75, 26, 16, 11], ⟨347, true, (161941/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,5, false⟩, [10, 68, 35, 76, 80, 4], ⟨357, true, (22083/125000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,1, false⟩, [11, 69, 36, 77, 26, 16, 74], ⟨137, false, (4073/10000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [12, 70, 37, 78, 25, 8], ⟨457, true, (62573/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [13, 71, 38, 79, 80, 23], ⟨157, true, (6611/50000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [14, 72, 39, 80, 59, 9], ⟨578, true, (133269/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [20, 1, 47, 4, 79, 76, 52], ⟨478, true, (105521/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [62, 2, 76, 3, 39, 37, 36], ⟨37, true, (217579/500000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (217579/500000)⟩, ⟨478, true, (105521/1000000)⟩, ⟨578, true, (133269/1000000)⟩, ⟨157, true, (6611/50000)⟩, ⟨457, true, (62573/500000)⟩, ⟨137, false, (4073/10000)⟩, ⟨357, true, (22083/125000)⟩, ⟨347, true, (161941/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [63, 3, 77, 4, 45, 36, 18], ⟨67, true, (111659/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [64, 4, 78, 5, 57, 36, 45], ⟨78, true, (57289/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [65, 5, 79, 6, 57, 64, 53], ⟨278, true, (120813/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [66, 6, 80, 7, 24, 26], ⟨347, false, (449507/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [67, 7, 81, 8, 23, 15, 84], ⟨367, true, (5691/50000)⟩⟩, ⟨.polynomial 83, [23, 44], ⟨15, true, (152801/1000000)⟩⟩, ⟨.polynomial 39, [97, 51, 25], ⟨34, true, (70237/200000)⟩⟩, ⟨.polynomial 65, [7, 21, 13], ⟨35, true, (184317/250000)⟩⟩]
def state29 : List Endpoint := [⟨35, true, (184317/250000)⟩, ⟨34, true, (70237/200000)⟩, ⟨15, true, (152801/1000000)⟩, ⟨367, true, (5691/50000)⟩, ⟨347, false, (449507/1000000)⟩, ⟨278, true, (120813/500000)⟩, ⟨78, true, (57289/250000)⟩, ⟨67, true, (111659/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [99, 26, 88], ⟨13, true, (117039/250000)⟩⟩, ⟨.polynomial 41, [50, 23, 13], ⟨45, true, (413081/1000000)⟩⟩, ⟨.polynomial 67, [24, 8, 12], ⟨58, true, (487871/1000000)⟩⟩, ⟨.polynomial 42, [31, 96, 30], ⟨234, true, (29799/100000)⟩⟩, ⟨.polynomial 0, [78, 32, 23], ⟨256, false, (465629/1000000)⟩⟩, ⟨.polynomial 1, [79, 96, 19], ⟨237, false, (19333/40000)⟩⟩, ⟨.polynomial 43, [34, 66, 94], ⟨123, true, (444829/1000000)⟩⟩, ⟨.polynomial 44, [35, 57, 10], ⟨237, true, (397653/1000000)⟩⟩]
def state30 : List Endpoint := [⟨237, true, (397653/1000000)⟩, ⟨123, true, (444829/1000000)⟩, ⟨237, false, (19333/40000)⟩, ⟨256, false, (465629/1000000)⟩, ⟨234, true, (29799/100000)⟩, ⟨58, true, (487871/1000000)⟩, ⟨45, true, (413081/1000000)⟩, ⟨13, true, (117039/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨237, true, (397653/1000000)⟩, ⟨123, true, (444829/1000000)⟩, ⟨237, false, (19333/40000)⟩, ⟨256, false, (465629/1000000)⟩, ⟨234, true, (29799/100000)⟩, ⟨58, true, (487871/1000000)⟩, ⟨45, true, (413081/1000000)⟩, ⟨13, true, (117039/250000)⟩, ⟨35, true, (184317/250000)⟩, ⟨34, true, (70237/200000)⟩, ⟨15, true, (152801/1000000)⟩, ⟨367, true, (5691/50000)⟩, ⟨347, false, (449507/1000000)⟩, ⟨278, true, (120813/500000)⟩, ⟨78, true, (57289/250000)⟩, ⟨67, true, (111659/500000)⟩, ⟨37, true, (217579/500000)⟩, ⟨478, true, (105521/1000000)⟩, ⟨578, true, (133269/1000000)⟩, ⟨157, true, (6611/50000)⟩, ⟨457, true, (62573/500000)⟩, ⟨137, false, (4073/10000)⟩, ⟨357, true, (22083/125000)⟩, ⟨347, true, (161941/1000000)⟩, ⟨247, false, (396743/1000000)⟩, ⟨78, false, (61171/125000)⟩, ⟨67, false, (16877/50000)⟩, ⟨356, true, (96683/500000)⟩, ⟨568, true, (26059/125000)⟩, ⟨456, true, (108443/500000)⟩, ⟨37, false, (108969/200000)⟩, ⟨356, false, (70789/250000)⟩, ⟨345, false, (481523/1000000)⟩, ⟨135, false, (854459/1000000)⟩, ⟨134, false, (616853/1000000)⟩, ⟨345, true, (145541/1000000)⟩, ⟨17, true, (91011/500000)⟩, ⟨256, true, (375839/1000000)⟩, ⟨247, true, (200043/1000000)⟩, ⟨178, true, (124867/1000000)⟩, ⟨167, true, (16009/100000)⟩, ⟨137, true, (216823/1000000)⟩, ⟨148, true, (153563/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 37, 38, 39, 40, 41, 45, 62, 63, 64, 65, 70, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 45, [38, 63, 20], ⟨245, true, (418189/1000000)⟩⟩, ⟨.polynomial 84, [64, 14, 19], ⟨258, true, (93579/200000)⟩⟩, ⟨.polynomial 46, [24, 43, 21], ⟨135, true, (525707/1000000)⟩⟩, ⟨.polynomial 47, [22, 58, 43], ⟨156, true, (38531/100000)⟩⟩, ⟨.polynomial 48, [23, 22, 43], ⟨158, true, (97589/250000)⟩⟩, ⟨.polynomial 68, [81, 10, 79, 75, 57], ⟨28, true, (25727/250000)⟩⟩, ⟨.polynomial 3, [7, 69, 6, 70, 52], ⟨127, true, (102167/500000)⟩⟩, ⟨.polynomial 69, [83, 34, 78, 74, 59], ⟨236, true, (94153/1000000)⟩⟩]
def state31 : List Endpoint := [⟨236, true, (94153/1000000)⟩, ⟨127, true, (102167/500000)⟩, ⟨28, true, (25727/250000)⟩, ⟨158, true, (97589/250000)⟩, ⟨156, true, (38531/100000)⟩, ⟨135, true, (525707/1000000)⟩, ⟨258, true, (93579/200000)⟩, ⟨245, true, (418189/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 4, [16, 69, 78, 43, 61], ⟨358, true, (131393/1000000)⟩⟩, ⟨.polynomial 5, [18, 69, 80, 71, 60], ⟨346, true, (111123/1000000)⟩⟩, ⟨.polynomial 70, [17, 1, 80, 7, 62], ⟨138, true, (237519/1000000)⟩⟩, ⟨.polynomial 49, [78, 22, 3, 33, 13], ⟨356, true, (197847/1000000)⟩⟩, ⟨.polynomial 71, [47, 1, 73, 9, 46], ⟨358, true, (67649/500000)⟩⟩, ⟨.polynomial 50, [22, 71, 19, 74, 45], ⟨48, true, (18451/125000)⟩⟩, ⟨.polynomial 72, [18, 56, 80, 75, 48], ⟨248, true, (145423/1000000)⟩⟩, ⟨.polynomial 52, [81, 32, 0, 72, 39], ⟨148, true, (159763/1000000)⟩⟩]
def state32 : List Endpoint := [⟨148, true, (159763/1000000)⟩, ⟨248, true, (145423/1000000)⟩, ⟨48, true, (18451/125000)⟩, ⟨358, true, (67649/500000)⟩, ⟨356, true, (197847/1000000)⟩, ⟨138, true, (237519/1000000)⟩, ⟨346, true, (111123/1000000)⟩, ⟨358, true, (131393/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 9, [90, 38, 24, 79, 62], ⟨57, true, (64377/500000)⟩⟩, ⟨.polynomial 10, [84, 72, 80, 5, 20], ⟨357, true, (11133/62500)⟩⟩, ⟨.polynomial 55, [17, 73, 81, 47, 21], ⟨457, true, (126843/1000000)⟩⟩, ⟨.polynomial 11, [83, 74, 82, 15, 22], ⟨157, true, (133459/1000000)⟩⟩, ⟨.polynomial 56, [83, 48, 18, 75, 23], ⟨578, true, (13509/100000)⟩⟩, ⟨.polynomial 73, [37, 78, 57, 44, 42], ⟨47, true, (42933/250000)⟩⟩, ⟨.polynomial 74, [86, 92, 17, 98, 20, 29, 74], ⟨128, true, (19069/50000)⟩⟩, ⟨.polynomial 75, [81, 39, 10, 1, 84, 6, 48], ⟨345, true, (77323/500000)⟩⟩]
def state33 : List Endpoint := [⟨345, true, (77323/500000)⟩, ⟨128, true, (19069/50000)⟩, ⟨47, true, (42933/250000)⟩, ⟨578, true, (13509/100000)⟩, ⟨157, true, (133459/1000000)⟩, ⟨457, true, (126843/1000000)⟩, ⟨357, true, (11133/62500)⟩, ⟨57, true, (64377/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 13, [31, 61, 84, 98, 95, 88, 70], ⟨16, true, (144227/500000)⟩⟩, ⟨.polynomial 14, [87, 62, 85, 24, 15, 89, 71], ⟨146, true, (12469/40000)⟩⟩, ⟨.polynomial 15, [88, 89, 83, 93, 49, 90, 70], ⟨137, true, (27361/125000)⟩⟩, ⟨.polynomial 16, [87, 90, 38, 91, 0, 64, 73], ⟨167, true, (327/2000)⟩⟩, ⟨.polynomial 57, [85, 26, 45, 92, 12, 91, 72], ⟨178, true, (127859/1000000)⟩⟩, ⟨.polynomial 85, [26, 101, 39, 21, 36, 66, 81], ⟨126, true, (136469/500000)⟩⟩, ⟨.polynomial 19, [96, 12, 87, 97, 23, 6, 63], ⟨247, true, (211023/1000000)⟩⟩, ⟨.polynomial 58, [41, 90, 26, 102, 36, 91, 62], ⟨18, true, (338631/1000000)⟩⟩]
def state34 : List Endpoint := [⟨18, true, (338631/1000000)⟩, ⟨247, true, (211023/1000000)⟩, ⟨126, true, (136469/500000)⟩, ⟨178, true, (127859/1000000)⟩, ⟨167, true, (327/2000)⟩, ⟨137, true, (27361/125000)⟩, ⟨146, true, (12469/40000)⟩, ⟨16, true, (144227/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨18, true, (338631/1000000)⟩, ⟨247, true, (211023/1000000)⟩, ⟨126, true, (136469/500000)⟩, ⟨178, true, (127859/1000000)⟩, ⟨167, true, (327/2000)⟩, ⟨137, true, (27361/125000)⟩, ⟨146, true, (12469/40000)⟩, ⟨16, true, (144227/500000)⟩, ⟨128, true, (19069/50000)⟩, ⟨578, true, (13509/100000)⟩, ⟨157, true, (133459/1000000)⟩, ⟨457, true, (126843/1000000)⟩, ⟨357, true, (11133/62500)⟩, ⟨57, true, (64377/500000)⟩, ⟨148, true, (159763/1000000)⟩, ⟨248, true, (145423/1000000)⟩, ⟨48, true, (18451/125000)⟩, ⟨358, true, (67649/500000)⟩, ⟨356, true, (197847/1000000)⟩, ⟨138, true, (237519/1000000)⟩, ⟨346, true, (111123/1000000)⟩, ⟨236, true, (94153/1000000)⟩, ⟨28, true, (25727/250000)⟩, ⟨237, false, (19333/40000)⟩, ⟨13, true, (117039/250000)⟩, ⟨35, true, (184317/250000)⟩, ⟨15, true, (152801/1000000)⟩, ⟨367, true, (5691/50000)⟩, ⟨347, false, (449507/1000000)⟩, ⟨278, true, (120813/500000)⟩, ⟨78, true, (57289/250000)⟩, ⟨67, true, (111659/500000)⟩, ⟨37, true, (217579/500000)⟩, ⟨137, false, (4073/10000)⟩, ⟨347, true, (161941/1000000)⟩, ⟨67, false, (16877/50000)⟩, ⟨456, true, (108443/500000)⟩, ⟨37, false, (108969/200000)⟩, ⟨135, false, (854459/1000000)⟩, ⟨256, true, (375839/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 34, 39, 40, 42, 43, 44, 45, 46, 47, 48, 53, 55, 58, 61, 62, 65, 69, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 86, [71, 27, 61, 32, 68, 34, 23], ⟨46, true, (19091/125000)⟩⟩, ⟨.polynomial 22, [64, 54, 13, 63, 60, 59, 24], ⟨145, true, (7837/20000)⟩⟩, ⟨.polynomial 23, [41, 55, 53, 64, 61, 8, 42], ⟨267, true, (47943/250000)⟩⟩, ⟨.polynomial 24, [28, 56, 29, 37, 27, 14, 41], ⟨47, true, (178701/1000000)⟩⟩, ⟨.polynomial 25, [71, 3, 24], ⟨34, true, (356851/1000000)⟩⟩, ⟨.polynomial 87, [42, 1, 33], ⟨34, false, (815651/1000000)⟩⟩, ⟨.polynomial 26, [55, 73, 24], ⟨56, false, (36603/62500)⟩⟩, ⟨.polynomial 78, [39, 20, 19], ⟨35, true, (18551/25000)⟩⟩]
def state35 : List Endpoint := [⟨35, true, (18551/25000)⟩, ⟨56, false, (36603/62500)⟩, ⟨34, false, (815651/1000000)⟩, ⟨34, true, (356851/1000000)⟩, ⟨47, true, (178701/1000000)⟩, ⟨267, true, (47943/250000)⟩, ⟨145, true, (7837/20000)⟩, ⟨46, true, (19091/125000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 27, [75, 15, 64], ⟨13, true, (237227/500000)⟩⟩, ⟨.polynomial 60, [22, 40, 60], ⟨56, true, (27817/62500)⟩⟩, ⟨.polynomial 61, [23, 40, 19], ⟨58, true, (493/1000)⟩⟩, ⟨.polynomial 79, [32, 72, 31], ⟨234, true, (74569/250000)⟩⟩, ⟨.polynomial 80, [55, 33, 51], ⟨356, false, (282997/1000000)⟩⟩, ⟨.polynomial 62, [56, 72, 25], ⟨237, false, (481861/1000000)⟩⟩, ⟨.polynomial 28, [35, 16, 70], ⟨123, true, (460091/1000000)⟩⟩, ⟨.polynomial 29, [36, 12, 42], ⟨237, true, (79949/200000)⟩⟩]
def state36 : List Endpoint := [⟨237, true, (79949/200000)⟩, ⟨123, true, (460091/1000000)⟩, ⟨237, false, (481861/1000000)⟩, ⟨356, false, (282997/1000000)⟩, ⟨234, true, (74569/250000)⟩, ⟨58, true, (493/1000)⟩, ⟨56, true, (27817/62500)⟩, ⟨13, true, (237227/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 30, [17, 75, 27], ⟨245, true, (215433/500000)⟩⟩, ⟨.polynomial 31, [76, 14, 68], ⟨256, true, (94443/250000)⟩⟩, ⟨.polynomial 88, [77, 47, 27], ⟨258, true, (117429/250000)⟩⟩, ⟨.polynomial 32, [31, 24, 29], ⟨135, true, (21219/40000)⟩⟩, ⟨.polynomial 81, [30, 71, 24], ⟨156, true, (389959/1000000)⟩⟩, ⟨.polynomial 33, [31, 30, 24], ⟨158, true, (49551/125000)⟩⟩, ⟨.polynomial 63, [29, 57], ⟨17, true, (96639/500000)⟩⟩, ⟨.polynomial 82, [59, 10], ⟨345, true, (156887/1000000)⟩⟩]
def state37 : List Endpoint := [⟨345, true, (156887/1000000)⟩, ⟨17, true, (96639/500000)⟩, ⟨158, true, (49551/125000)⟩, ⟨156, true, (389959/1000000)⟩, ⟨135, true, (21219/40000)⟩, ⟨258, true, (117429/250000)⟩, ⟨256, true, (94443/250000)⟩, ⟨245, true, (215433/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 89, [43, 57], ⟨378, true, (17869/125000)⟩⟩, ⟨.polynomial 64, [23], ⟨134, false, (12163/20000)⟩⟩, ⟨.polynomial 36, [2], ⟨135, false, (843113/1000000)⟩⟩, ⟨.polynomial 36, [7], ⟨345, false, (18781/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [77, 46, 18, 95, 100, 91], ⟨236, true, (94629/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [77, 85, 36, 96, 24, 87], ⟨346, true, (111921/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [78, 86, 37, 97, 19, 47, 8], ⟨568, true, (44499/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [74, 49, 13, 2, 100, 22, 57], ⟨16, true, (291889/1000000)⟩⟩]
def state38 : List Endpoint := [⟨16, true, (291889/1000000)⟩, ⟨568, true, (44499/200000)⟩, ⟨346, true, (111921/1000000)⟩, ⟨236, true, (94629/1000000)⟩, ⟨345, false, (18781/40000)⟩, ⟨135, false, (843113/1000000)⟩, ⟨134, false, (12163/20000)⟩, ⟨378, true, (17869/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 2,5, false⟩, [75, 50, 14, 3, 75], ⟨256, false, (460513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [76, 51, 15, 4, 76], ⟨356, false, (70147/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [77, 46, 93, 18, 106, 83], ⟨37, false, (33681/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [78, 47, 94, 19, 105, 27], ⟨57, true, (16207/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [78, 92, 38, 7, 19, 12, 34], ⟨456, true, (114591/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, false⟩, [23, 64, 34, 8, 100, 49], ⟨356, true, (19891/100000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,6, true⟩, [5, 89, 35, 97, 106, 31], ⟨67, false, (165163/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,8, true⟩, [6, 90, 36, 98, 61, 83, 103], ⟨78, false, (241459/500000)⟩⟩]
def state39 : List Endpoint := [⟨78, false, (241459/500000)⟩, ⟨67, false, (165163/500000)⟩, ⟨356, true, (19891/100000)⟩, ⟨456, true, (114591/500000)⟩, ⟨57, true, (16207/125000)⟩, ⟨37, false, (33681/62500)⟩, ⟨356, false, (70147/250000)⟩, ⟨256, false, (460513/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨78, false, (241459/500000)⟩, ⟨67, false, (165163/500000)⟩, ⟨356, true, (19891/100000)⟩, ⟨456, true, (114591/500000)⟩, ⟨57, true, (16207/125000)⟩, ⟨37, false, (33681/62500)⟩, ⟨356, false, (70147/250000)⟩, ⟨256, false, (460513/1000000)⟩, ⟨16, true, (291889/1000000)⟩, ⟨568, true, (44499/200000)⟩, ⟨346, true, (111921/1000000)⟩, ⟨236, true, (94629/1000000)⟩, ⟨345, false, (18781/40000)⟩, ⟨135, false, (843113/1000000)⟩, ⟨134, false, (12163/20000)⟩, ⟨378, true, (17869/125000)⟩, ⟨345, true, (156887/1000000)⟩, ⟨17, true, (96639/500000)⟩, ⟨156, true, (389959/1000000)⟩, ⟨258, true, (117429/250000)⟩, ⟨256, true, (94443/250000)⟩, ⟨245, true, (215433/500000)⟩, ⟨123, true, (460091/1000000)⟩, ⟨234, true, (74569/250000)⟩, ⟨58, true, (493/1000)⟩, ⟨56, true, (27817/62500)⟩, ⟨13, true, (237227/500000)⟩, ⟨35, true, (18551/25000)⟩, ⟨56, false, (36603/62500)⟩, ⟨34, false, (815651/1000000)⟩, ⟨34, true, (356851/1000000)⟩, ⟨47, true, (178701/1000000)⟩, ⟨267, true, (47943/250000)⟩, ⟨46, true, (19091/125000)⟩, ⟨18, true, (338631/1000000)⟩, ⟨247, true, (211023/1000000)⟩, ⟨126, true, (136469/500000)⟩, ⟨178, true, (127859/1000000)⟩, ⟨167, true, (327/2000)⟩, ⟨137, true, (27361/125000)⟩, ⟨128, true, (19069/50000)⟩, ⟨148, true, (159763/1000000)⟩, ⟨248, true, (145423/1000000)⟩, ⟨48, true, (18451/125000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 48, 54, 55, 56, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [7, 54, 32, 62, 45, 64], ⟨247, false, (39253/100000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,4, false⟩, [8, 55, 33, 63, 24, 17, 11], ⟨347, true, (4207/25000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,5, false⟩, [9, 56, 34, 64, 68, 4], ⟨357, true, (90161/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,1, false⟩, [10, 57, 35, 65, 25, 16, 62], ⟨137, false, (195443/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,6, false⟩, [11, 58, 36, 66, 15, 10], ⟨367, false, (2963/20000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [12, 59, 37, 67, 26, 8], ⟨457, true, (26659/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [13, 60, 38, 68, 69, 24], ⟨157, true, (135881/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [14, 61, 39, 69, 26, 16], ⟨578, true, (139791/1000000)⟩⟩]
def state40 : List Endpoint := [⟨578, true, (139791/1000000)⟩, ⟨157, true, (135881/1000000)⟩, ⟨457, true, (26659/200000)⟩, ⟨367, false, (2963/20000)⟩, ⟨137, false, (195443/500000)⟩, ⟨357, true, (90161/500000)⟩, ⟨347, true, (4207/25000)⟩, ⟨247, false, (39253/100000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 1, 47, 5, 68, 65, 49], ⟨478, true, (107279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [53, 2, 65, 3, 83, 82, 81], ⟨27, true, (120531/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 3, 66, 4, 40, 37, 36], ⟨37, true, (44839/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [55, 4, 67, 5, 44, 36, 19], ⟨67, true, (234027/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [56, 5, 68, 6, 55, 36, 46], ⟨78, true, (62491/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [57, 6, 69, 7, 55, 32, 53], ⟨278, true, (254937/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [58, 7, 70, 8, 26, 28], ⟨347, false, (109587/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [59, 8, 71, 9, 25, 17, 74], ⟨367, true, (115077/1000000)⟩⟩]
def state41 : List Endpoint := [⟨367, true, (115077/1000000)⟩, ⟨347, false, (109587/250000)⟩, ⟨278, true, (254937/1000000)⟩, ⟨78, true, (62491/250000)⟩, ⟨67, true, (234027/1000000)⟩, ⟨37, true, (44839/100000)⟩, ⟨27, true, (120531/1000000)⟩, ⟨478, true, (107279/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 83, [24, 44], ⟨15, true, (6377/40000)⟩⟩, ⟨.polynomial 39, [87, 50, 27], ⟨34, true, (357649/1000000)⟩⟩, ⟨.polynomial 90, [70, 88, 20], ⟨56, false, (116917/200000)⟩⟩, ⟨.polynomial 65, [8, 23, 16], ⟨35, true, (23699/31250)⟩⟩, ⟨.polynomial 40, [90, 28, 79], ⟨13, true, (477889/1000000)⟩⟩, ⟨.polynomial 41, [52, 25, 15], ⟨45, true, (110413/250000)⟩⟩, ⟨.polynomial 67, [26, 9, 14], ⟨58, true, (519411/1000000)⟩⟩, ⟨.polynomial 42, [34, 87, 33], ⟨234, true, (5991/20000)⟩⟩]
def state42 : List Endpoint := [⟨234, true, (5991/20000)⟩, ⟨58, true, (519411/1000000)⟩, ⟨45, true, (110413/250000)⟩, ⟨13, true, (477889/1000000)⟩, ⟨35, true, (23699/31250)⟩, ⟨56, false, (116917/200000)⟩, ⟨34, true, (357649/1000000)⟩, ⟨15, true, (6377/40000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 0, [70, 35, 26], ⟨256, false, (9189/20000)⟩⟩, ⟨.polynomial 1, [71, 87, 22], ⟨237, false, (479667/1000000)⟩⟩, ⟨.polynomial 43, [37, 62, 85], ⟨123, true, (460567/1000000)⟩⟩, ⟨.polynomial 44, [1, 38, 11], ⟨267, false, (269961/1000000)⟩⟩, ⟨.polynomial 45, [63, 90, 22], ⟨245, true, (218659/500000)⟩⟩, ⟨.polynomial 84, [91, 15, 21], ⟨258, true, (30483/62500)⟩⟩, ⟨.polynomial 46, [27, 69, 23], ⟨135, true, (535091/1000000)⟩⟩, ⟨.polynomial 47, [24, 85, 69], ⟨156, true, (392381/1000000)⟩⟩]
def state43 : List Endpoint := [⟨156, true, (392381/1000000)⟩, ⟨135, true, (535091/1000000)⟩, ⟨258, true, (30483/62500)⟩, ⟨245, true, (218659/500000)⟩, ⟨267, false, (269961/1000000)⟩, ⟨123, true, (460567/1000000)⟩, ⟨237, false, (479667/1000000)⟩, ⟨256, false, (9189/20000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 48, [25, 24, 69], ⟨158, true, (403531/1000000)⟩⟩, ⟨.polynomial 91, [106, 100, 104, 10, 14], ⟨28, true, (3381/31250)⟩⟩, ⟨.polynomial 69, [109, 36, 104, 100, 86], ⟨236, true, (94741/1000000)⟩⟩, ⟨.polynomial 4, [15, 95, 104, 51, 64], ⟨358, true, (140133/1000000)⟩⟩, ⟨.polynomial 5, [18, 95, 106, 97, 87], ⟨346, true, (112033/1000000)⟩⟩, ⟨.polynomial 70, [16, 1, 106, 6, 89], ⟨138, true, (246731/1000000)⟩⟩, ⟨.polynomial 49, [104, 22, 3, 35, 12], ⟨356, true, (202113/1000000)⟩⟩, ⟨.polynomial 71, [55, 1, 99, 8, 53], ⟨358, true, (145477/1000000)⟩⟩]
def state44 : List Endpoint := [⟨358, true, (145477/1000000)⟩, ⟨356, true, (202113/1000000)⟩, ⟨138, true, (246731/1000000)⟩, ⟨346, true, (112033/1000000)⟩, ⟨358, true, (140133/1000000)⟩, ⟨236, true, (94741/1000000)⟩, ⟨28, true, (3381/31250)⟩, ⟨158, true, (403531/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨358, true, (145477/1000000)⟩, ⟨356, true, (202113/1000000)⟩, ⟨138, true, (246731/1000000)⟩, ⟨346, true, (112033/1000000)⟩, ⟨236, true, (94741/1000000)⟩, ⟨28, true, (3381/31250)⟩, ⟨158, true, (403531/1000000)⟩, ⟨156, true, (392381/1000000)⟩, ⟨135, true, (535091/1000000)⟩, ⟨258, true, (30483/62500)⟩, ⟨245, true, (218659/500000)⟩, ⟨267, false, (269961/1000000)⟩, ⟨123, true, (460567/1000000)⟩, ⟨237, false, (479667/1000000)⟩, ⟨256, false, (9189/20000)⟩, ⟨234, true, (5991/20000)⟩, ⟨45, true, (110413/250000)⟩, ⟨13, true, (477889/1000000)⟩, ⟨35, true, (23699/31250)⟩, ⟨34, true, (357649/1000000)⟩, ⟨15, true, (6377/40000)⟩, ⟨367, true, (115077/1000000)⟩, ⟨347, false, (109587/250000)⟩, ⟨78, true, (62491/250000)⟩, ⟨67, true, (234027/1000000)⟩, ⟨37, true, (44839/100000)⟩, ⟨27, true, (120531/1000000)⟩, ⟨478, true, (107279/1000000)⟩, ⟨367, false, (2963/20000)⟩, ⟨137, false, (195443/500000)⟩, ⟨347, true, (4207/25000)⟩, ⟨247, false, (39253/100000)⟩, ⟨78, false, (241459/500000)⟩, ⟨67, false, (165163/500000)⟩, ⟨456, true, (114591/500000)⟩, ⟨37, false, (33681/62500)⟩, ⟨568, true, (44499/200000)⟩, ⟨345, false, (18781/40000)⟩, ⟨135, false, (843113/1000000)⟩, ⟨134, false, (12163/20000)⟩, ⟨378, true, (17869/125000)⟩, ⟨17, true, (96639/500000)⟩, ⟨256, true, (94443/250000)⟩, ⟨148, true, (159763/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 30, 31, 35, 36, 38, 39, 40, 41, 43, 45, 49, 52, 53, 54, 55, 57, 60, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 50, [19, 57, 16, 60, 37], ⟨48, true, (158319/1000000)⟩⟩, ⟨.polynomial 72, [16, 44, 66, 61, 40], ⟨248, true, (150951/1000000)⟩⟩, ⟨.polynomial 52, [67, 29, 0, 58, 33], ⟨148, true, (20613/125000)⟩⟩, ⟨.polynomial 10, [69, 57, 65, 4, 17], ⟨357, true, (181387/1000000)⟩⟩, ⟨.polynomial 55, [14, 58, 66, 38, 18], ⟨457, true, (13491/100000)⟩⟩, ⟨.polynomial 11, [68, 59, 67, 12, 19], ⟨157, true, (27337/200000)⟩⟩, ⟨.polynomial 56, [68, 42, 15, 60, 20], ⟨578, true, (1797/12500)⟩⟩, ⟨.polynomial 92, [24, 63, 48, 68, 36], ⟨14, true, (65997/200000)⟩⟩]
def state45 : List Endpoint := [⟨14, true, (65997/200000)⟩, ⟨578, true, (1797/12500)⟩, ⟨157, true, (27337/200000)⟩, ⟨457, true, (13491/100000)⟩, ⟨357, true, (181387/1000000)⟩, ⟨148, true, (20613/125000)⟩, ⟨248, true, (150951/1000000)⟩, ⟨48, true, (158319/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 93, [34, 4, 33, 70, 21], ⟨57, true, (66257/500000)⟩⟩, ⟨.polynomial 73, [34, 65, 50, 39, 38], ⟨47, true, (189889/1000000)⟩⟩, ⟨.polynomial 94, [73, 35, 4, 85, 72, 27, 62], ⟨127, true, (209927/1000000)⟩⟩, ⟨.polynomial 74, [74, 80, 17, 86, 20, 28, 63], ⟨128, true, (398787/1000000)⟩⟩, ⟨.polynomial 95, [73, 3, 68, 30, 42, 32, 61], ⟨137, true, (225101/1000000)⟩⟩, ⟨.polynomial 75, [70, 38, 13, 3, 73, 4, 45], ⟨345, true, (169073/1000000)⟩⟩, ⟨.polynomial 13, [31, 56, 73, 87, 84, 77, 60], ⟨16, true, (147269/500000)⟩⟩, ⟨.polynomial 14, [76, 57, 74, 25, 18, 78, 61], ⟨146, true, (315553/1000000)⟩⟩]
def state46 : List Endpoint := [⟨146, true, (315553/1000000)⟩, ⟨16, true, (147269/500000)⟩, ⟨345, true, (169073/1000000)⟩, ⟨137, true, (225101/1000000)⟩, ⟨128, true, (398787/1000000)⟩, ⟨127, true, (209927/1000000)⟩, ⟨47, true, (189889/1000000)⟩, ⟨57, true, (66257/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 57, [72, 25, 43, 79, 13, 78, 61], ⟨178, true, (65973/500000)⟩⟩, ⟨.polynomial 85, [25, 88, 37, 21, 34, 59, 69], ⟨126, true, (279979/1000000)⟩⟩, ⟨.polynomial 96, [10, 14, 74, 36, 59, 4, 56], ⟨47, true, (193403/1000000)⟩⟩, ⟨.polynomial 19, [84, 15, 75, 85, 8, 5, 57], ⟨247, true, (220307/1000000)⟩⟩, ⟨.polynomial 97, [61, 78, 3, 90, 43, 79, 48], ⟨18, true, (361069/1000000)⟩⟩, ⟨.polynomial 86, [95, 42, 85, 46, 92, 51, 34], ⟨46, true, (158109/1000000)⟩⟩, ⟨.polynomial 23, [64, 78, 76, 87, 84, 6, 66], ⟨267, true, (48181/250000)⟩⟩, ⟨.polynomial 23, [65, 79, 77, 88, 85, 7, 34], ⟨145, true, (200813/500000)⟩⟩]
def state47 : List Endpoint := [⟨145, true, (200813/500000)⟩, ⟨267, true, (48181/250000)⟩, ⟨46, true, (158109/1000000)⟩, ⟨18, true, (361069/1000000)⟩, ⟨247, true, (220307/1000000)⟩, ⟨47, true, (193403/1000000)⟩, ⟨126, true, (279979/1000000)⟩, ⟨178, true, (65973/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 98, [39, 7, 89, 64, 36, 51, 63], ⟨278, true, (257307/1000000)⟩⟩, ⟨.polynomial 25, [95, 3, 28], ⟨34, true, (181571/500000)⟩⟩, ⟨.polynomial 87, [61, 7, 48], ⟨34, false, (783841/1000000)⟩⟩, ⟨.polynomial 78, [52, 18, 23], ⟨35, true, (762291/1000000)⟩⟩, ⟨.polynomial 78, [80, 53, 24], ⟨57, false, (123359/500000)⟩⟩, ⟨.polynomial 27, [99, 14, 88], ⟨13, true, (240269/500000)⟩⟩, ⟨.polynomial 99, [11, 21, 25], ⟨45, true, (460827/1000000)⟩⟩, ⟨.polynomial 60, [22, 55, 85], ⟨56, true, (459541/1000000)⟩⟩]
def state48 : List Endpoint := [⟨56, true, (459541/1000000)⟩, ⟨45, true, (460827/1000000)⟩, ⟨13, true, (240269/500000)⟩, ⟨57, false, (123359/500000)⟩, ⟨35, true, (762291/1000000)⟩, ⟨34, false, (783841/1000000)⟩, ⟨34, true, (181571/500000)⟩, ⟨278, true, (257307/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨56, true, (459541/1000000)⟩, ⟨45, true, (460827/1000000)⟩, ⟨13, true, (240269/500000)⟩, ⟨57, false, (123359/500000)⟩, ⟨35, true, (762291/1000000)⟩, ⟨34, false, (783841/1000000)⟩, ⟨34, true, (181571/500000)⟩, ⟨278, true, (257307/1000000)⟩, ⟨145, true, (200813/500000)⟩, ⟨267, true, (48181/250000)⟩, ⟨46, true, (158109/1000000)⟩, ⟨18, true, (361069/1000000)⟩, ⟨247, true, (220307/1000000)⟩, ⟨47, true, (193403/1000000)⟩, ⟨126, true, (279979/1000000)⟩, ⟨178, true, (65973/500000)⟩, ⟨16, true, (147269/500000)⟩, ⟨345, true, (169073/1000000)⟩, ⟨137, true, (225101/1000000)⟩, ⟨128, true, (398787/1000000)⟩, ⟨57, true, (66257/500000)⟩, ⟨578, true, (1797/12500)⟩, ⟨157, true, (27337/200000)⟩, ⟨457, true, (13491/100000)⟩, ⟨357, true, (181387/1000000)⟩, ⟨148, true, (20613/125000)⟩, ⟨248, true, (150951/1000000)⟩, ⟨48, true, (158319/1000000)⟩, ⟨358, true, (145477/1000000)⟩, ⟨356, true, (202113/1000000)⟩, ⟨138, true, (246731/1000000)⟩, ⟨346, true, (112033/1000000)⟩, ⟨236, true, (94741/1000000)⟩, ⟨28, true, (3381/31250)⟩, ⟨15, true, (6377/40000)⟩, ⟨367, true, (115077/1000000)⟩, ⟨78, true, (62491/250000)⟩, ⟨67, true, (234027/1000000)⟩, ⟨367, false, (2963/20000)⟩, ⟨137, false, (195443/500000)⟩, ⟨67, false, (165163/500000)⟩, ⟨37, false, (33681/62500)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 52, 53, 55, 56, 60, 61, 65, 67, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 61, [20, 36, 21], ⟨58, true, (263119/500000)⟩⟩, ⟨.polynomial 79, [33, 63, 32], ⟨234, true, (149887/500000)⟩⟩, ⟨.polynomial 62, [46, 62, 26], ⟨237, false, (239301/500000)⟩⟩, ⟨.polynomial 28, [35, 17, 60], ⟨123, true, (11693/25000)⟩⟩, ⟨.polynomial 100, [0, 1, 22], ⟨127, true, (214219/1000000)⟩⟩, ⟨.polynomial 29, [37, 14, 40], ⟨237, true, (201271/500000)⟩⟩, ⟨.polynomial 30, [18, 66, 29], ⟨245, true, (448217/1000000)⟩⟩, ⟨.polynomial 31, [67, 16, 59], ⟨256, true, (94681/250000)⟩⟩]
def state49 : List Endpoint := [⟨256, true, (94681/250000)⟩, ⟨245, true, (448217/1000000)⟩, ⟨237, true, (201271/500000)⟩, ⟨127, true, (214219/1000000)⟩, ⟨123, true, (11693/25000)⟩, ⟨237, false, (239301/500000)⟩, ⟨234, true, (149887/500000)⟩, ⟨58, true, (263119/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 88, [68, 15, 29], ⟨258, true, (494067/1000000)⟩⟩, ⟨.polynomial 32, [33, 27, 31], ⟨135, true, (543173/1000000)⟩⟩, ⟨.polynomial 101, [67, 28, 48], ⟨167, true, (169951/1000000)⟩⟩, ⟨.polynomial 81, [33, 63, 0], ⟨156, true, (99909/250000)⟩⟩, ⟨.polynomial 33, [34, 33, 27], ⟨158, true, (412391/1000000)⟩⟩, ⟨.polynomial 63, [29, 53], ⟨17, true, (199431/1000000)⟩⟩, ⟨.polynomial 89, [44, 53], ⟨378, true, (30491/200000)⟩⟩, ⟨.polynomial 64, [23], ⟨134, false, (299187/500000)⟩⟩]
def state50 : List Endpoint := [⟨134, false, (299187/500000)⟩, ⟨378, true, (30491/200000)⟩, ⟨17, true, (199431/1000000)⟩, ⟨158, true, (412391/1000000)⟩, ⟨156, true, (99909/250000)⟩, ⟨167, true, (169951/1000000)⟩, ⟨135, true, (543173/1000000)⟩, ⟨258, true, (494067/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 36, [33], ⟨135, false, (830927/1000000)⟩⟩, ⟨.polynomial 36, [7], ⟨345, false, (456827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [68, 47, 18, 86, 91, 82], ⟨236, true, (95081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [68, 76, 35, 87, 25, 78], ⟨346, true, (112807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [69, 77, 36, 88, 21, 37, 28], ⟨456, true, (242953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 78, 37, 89, 20, 49, 8], ⟨568, true, (236741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [63, 57, 59, 90, 72, 25], ⟨56, false, (290321/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [0, 75, 60, 43, 29, 40, 3], ⟨347, true, (8779/50000)⟩⟩]
def state51 : List Endpoint := [⟨347, true, (8779/50000)⟩, ⟨56, false, (290321/500000)⟩, ⟨568, true, (236741/1000000)⟩, ⟨456, true, (242953/1000000)⟩, ⟨346, true, (112807/1000000)⟩, ⟨236, true, (95081/1000000)⟩, ⟨345, false, (456827/1000000)⟩, ⟨135, false, (830927/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [68, 53, 16, 5, 94, 26, 58], ⟨16, true, (18519/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,5, false⟩, [69, 54, 17, 6, 69], ⟨256, false, (91159/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [70, 55, 18, 7, 70], ⟨356, false, (17449/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [71, 51, 87, 21, 100, 77], ⟨37, false, (5347/10000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [72, 52, 88, 22, 99, 32], ⟨57, true, (33213/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,3, true⟩, [26, 64, 38, 10, 102, 1], ⟨36, false, (8423/50000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, false⟩, [27, 65, 39, 11, 94, 54], ⟨356, true, (202903/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,3, true⟩, [5, 83, 40, 91, 104, 81, 1], ⟨37, false, (534213/1000000)⟩⟩]
def state52 : List Endpoint := [⟨37, false, (534213/1000000)⟩, ⟨356, true, (202903/1000000)⟩, ⟨36, false, (8423/50000)⟩, ⟨57, true, (33213/250000)⟩, ⟨37, false, (5347/10000)⟩, ⟨356, false, (17449/62500)⟩, ⟨256, false, (91159/200000)⟩, ⟨16, true, (18519/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 0,6, true⟩, [6, 84, 41, 92, 101, 9], ⟨67, false, (4059/12500)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,8, true⟩, [7, 85, 42, 93, 66, 78, 98], ⟨78, false, (95553/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,5, false⟩, [8, 86, 43, 94, 98, 3], ⟨357, true, (183003/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,1, false⟩, [9, 87, 44, 95, 31, 18, 92], ⟨137, false, (94359/250000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,6, false⟩, [10, 88, 45, 96, 17, 9], ⟨367, false, (29171/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [11, 89, 46, 97, 30, 16], ⟨457, true, (5641/40000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [12, 90, 47, 98, 99, 26], ⟨157, true, (69631/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [13, 91, 48, 99, 30, 17], ⟨578, true, (149113/1000000)⟩⟩]
def state53 : List Endpoint := [⟨578, true, (149113/1000000)⟩, ⟨157, true, (69631/500000)⟩, ⟨457, true, (5641/40000)⟩, ⟨367, false, (29171/200000)⟩, ⟨137, false, (94359/250000)⟩, ⟨357, true, (183003/1000000)⟩, ⟨78, false, (95553/200000)⟩, ⟨67, false, (4059/12500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨578, true, (149113/1000000)⟩, ⟨157, true, (69631/500000)⟩, ⟨457, true, (5641/40000)⟩, ⟨367, false, (29171/200000)⟩, ⟨137, false, (94359/250000)⟩, ⟨357, true, (183003/1000000)⟩, ⟨78, false, (95553/200000)⟩, ⟨67, false, (4059/12500)⟩, ⟨37, false, (534213/1000000)⟩, ⟨356, true, (202903/1000000)⟩, ⟨57, true, (33213/250000)⟩, ⟨16, true, (18519/62500)⟩, ⟨347, true, (8779/50000)⟩, ⟨56, false, (290321/500000)⟩, ⟨568, true, (236741/1000000)⟩, ⟨456, true, (242953/1000000)⟩, ⟨346, true, (112807/1000000)⟩, ⟨236, true, (95081/1000000)⟩, ⟨345, false, (456827/1000000)⟩, ⟨135, false, (830927/1000000)⟩, ⟨134, false, (299187/500000)⟩, ⟨378, true, (30491/200000)⟩, ⟨17, true, (199431/1000000)⟩, ⟨167, true, (169951/1000000)⟩, ⟨258, true, (494067/1000000)⟩, ⟨256, true, (94681/250000)⟩, ⟨127, true, (214219/1000000)⟩, ⟨123, true, (11693/25000)⟩, ⟨234, true, (149887/500000)⟩, ⟨58, true, (263119/500000)⟩, ⟨56, true, (459541/1000000)⟩, ⟨13, true, (240269/500000)⟩, ⟨35, true, (762291/1000000)⟩, ⟨34, false, (783841/1000000)⟩, ⟨34, true, (181571/500000)⟩, ⟨145, true, (200813/500000)⟩, ⟨46, true, (158109/1000000)⟩, ⟨18, true, (361069/1000000)⟩, ⟨247, true, (220307/1000000)⟩, ⟨47, true, (193403/1000000)⟩, ⟨126, true, (279979/1000000)⟩, ⟨178, true, (65973/500000)⟩, ⟨345, true, (169073/1000000)⟩, ⟨137, true, (225101/1000000)⟩, ⟨128, true, (398787/1000000)⟩, ⟨148, true, (20613/125000)⟩, ⟨248, true, (150951/1000000)⟩, ⟨48, true, (158319/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 32, 35, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50, 51, 52, 53, 54, 55, 57, 58, 59, 65, 66, 67, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [19, 1, 43, 5, 64, 61, 45], ⟨478, true, (27209/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [49, 2, 61, 3, 79, 78, 77], ⟨27, true, (120937/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [50, 3, 62, 4, 36, 34, 33], ⟨37, true, (458553/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 4, 63, 5, 39, 33, 14], ⟨67, true, (12129/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [52, 5, 64, 6, 51, 33, 41], ⟨78, true, (269963/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [53, 6, 65, 7, 33, 75, 32], ⟨237, true, (203521/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [54, 7, 66, 8, 52, 30, 50], ⟨278, true, (269797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [55, 8, 67, 9, 23, 16, 70], ⟨367, true, (116071/1000000)⟩⟩]
def state54 : List Endpoint := [⟨367, true, (116071/1000000)⟩, ⟨278, true, (269797/1000000)⟩, ⟨237, true, (203521/500000)⟩, ⟨78, true, (269963/1000000)⟩, ⟨67, true, (12129/50000)⟩, ⟨37, true, (458553/1000000)⟩, ⟨27, true, (120937/1000000)⟩, ⟨478, true, (27209/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 83, [19, 21], ⟨15, true, (32597/200000)⟩⟩, ⟨.polynomial 39, [83, 45, 25], ⟨34, true, (90979/250000)⟩⟩, ⟨.polynomial 90, [66, 84, 19], ⟨56, false, (36287/62500)⟩⟩, ⟨.polynomial 65, [8, 21, 16], ⟨35, true, (96801/125000)⟩⟩, ⟨.polynomial 40, [86, 23, 75], ⟨13, true, (7536/15625)⟩⟩, ⟨.polynomial 41, [52, 23, 15], ⟨45, true, (5841/12500)⟩⟩, ⟨.polynomial 67, [24, 9, 14], ⟨58, true, (68991/125000)⟩⟩, ⟨.polynomial 42, [32, 83, 31], ⟨234, true, (37611/125000)⟩⟩]
def state55 : List Endpoint := [⟨234, true, (37611/125000)⟩, ⟨58, true, (68991/125000)⟩, ⟨45, true, (5841/12500)⟩, ⟨13, true, (7536/15625)⟩, ⟨35, true, (96801/125000)⟩, ⟨56, false, (36287/62500)⟩, ⟨34, true, (90979/250000)⟩, ⟨15, true, (32597/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 0, [66, 33, 25], ⟨256, false, (91001/200000)⟩⟩, ⟨.polynomial 1, [67, 83, 22], ⟨237, false, (238493/500000)⟩⟩, ⟨.polynomial 43, [35, 58, 81], ⟨123, true, (23403/50000)⟩⟩, ⟨.polynomial 44, [1, 36, 11], ⟨267, false, (132917/500000)⟩⟩, ⟨.polynomial 45, [58, 86, 22], ⟨245, true, (113583/250000)⟩⟩, ⟨.polynomial 84, [87, 14, 21], ⟨258, true, (51191/100000)⟩⟩, ⟨.polynomial 46, [27, 65, 23], ⟨135, true, (273683/500000)⟩⟩, ⟨.polynomial 47, [24, 81, 46], ⟨156, true, (402213/1000000)⟩⟩]
def state56 : List Endpoint := [⟨156, true, (402213/1000000)⟩, ⟨135, true, (273683/500000)⟩, ⟨258, true, (51191/100000)⟩, ⟨245, true, (113583/250000)⟩, ⟨267, false, (132917/500000)⟩, ⟨123, true, (23403/50000)⟩, ⟨237, false, (238493/500000)⟩, ⟨256, false, (91001/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 48, [25, 24, 65], ⟨158, true, (420321/1000000)⟩⟩, ⟨.polynomial 91, [102, 96, 100, 10, 14], ⟨28, true, (3567/31250)⟩⟩, ⟨.polynomial 69, [105, 35, 100, 96, 82], ⟨236, true, (19033/200000)⟩⟩, ⟨.polynomial 4, [15, 91, 100, 69, 60], ⟨358, true, (7603/50000)⟩⟩, ⟨.polynomial 5, [18, 91, 102, 93, 83], ⟨346, true, (28229/250000)⟩⟩, ⟨.polynomial 70, [16, 1, 102, 6, 85], ⟨138, true, (257907/1000000)⟩⟩, ⟨.polynomial 49, [100, 22, 3, 35, 12], ⟨356, true, (205391/1000000)⟩⟩, ⟨.polynomial 71, [73, 1, 95, 8, 51], ⟨358, true, (19743/125000)⟩⟩]
def state57 : List Endpoint := [⟨358, true, (19743/125000)⟩, ⟨356, true, (205391/1000000)⟩, ⟨138, true, (257907/1000000)⟩, ⟨346, true, (28229/250000)⟩, ⟨358, true, (7603/50000)⟩, ⟨236, true, (19033/200000)⟩, ⟨28, true, (3567/31250)⟩, ⟨158, true, (420321/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨358, true, (19743/125000)⟩, ⟨356, true, (205391/1000000)⟩, ⟨138, true, (257907/1000000)⟩, ⟨346, true, (28229/250000)⟩, ⟨236, true, (19033/200000)⟩, ⟨28, true, (3567/31250)⟩, ⟨158, true, (420321/1000000)⟩, ⟨156, true, (402213/1000000)⟩, ⟨135, true, (273683/500000)⟩, ⟨258, true, (51191/100000)⟩, ⟨245, true, (113583/250000)⟩, ⟨267, false, (132917/500000)⟩, ⟨123, true, (23403/50000)⟩, ⟨237, false, (238493/500000)⟩, ⟨256, false, (91001/200000)⟩, ⟨234, true, (37611/125000)⟩, ⟨45, true, (5841/12500)⟩, ⟨13, true, (7536/15625)⟩, ⟨35, true, (96801/125000)⟩, ⟨34, true, (90979/250000)⟩, ⟨15, true, (32597/200000)⟩, ⟨367, true, (116071/1000000)⟩, ⟨237, true, (203521/500000)⟩, ⟨78, true, (269963/1000000)⟩, ⟨67, true, (12129/50000)⟩, ⟨37, true, (458553/1000000)⟩, ⟨27, true, (120937/1000000)⟩, ⟨478, true, (27209/250000)⟩, ⟨367, false, (29171/200000)⟩, ⟨137, false, (94359/250000)⟩, ⟨78, false, (95553/200000)⟩, ⟨67, false, (4059/12500)⟩, ⟨37, false, (534213/1000000)⟩, ⟨347, true, (8779/50000)⟩, ⟨568, true, (236741/1000000)⟩, ⟨456, true, (242953/1000000)⟩, ⟨345, false, (456827/1000000)⟩, ⟨135, false, (830927/1000000)⟩, ⟨134, false, (299187/500000)⟩, ⟨378, true, (30491/200000)⟩, ⟨17, true, (199431/1000000)⟩, ⟨256, true, (94681/250000)⟩, ⟨127, true, (214219/1000000)⟩, ⟨145, true, (200813/500000)⟩, ⟨148, true, (20613/125000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 26, 27, 28, 29, 30, 31, 35, 36, 38, 39, 40, 44, 46, 47, 50, 51, 52, 53, 54, 57, 58, 67, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 50, [19, 58, 16, 61, 36], ⟨48, true, (169213/1000000)⟩⟩, ⟨.polynomial 72, [16, 45, 67, 62, 39], ⟨248, true, (3909/25000)⟩⟩, ⟨.polynomial 7, [64, 60, 63, 45, 38], ⟨148, true, (17081/100000)⟩⟩, ⟨.polynomial 10, [70, 58, 66, 4, 17], ⟨357, true, (183829/1000000)⟩⟩, ⟨.polynomial 55, [14, 59, 67, 39, 18], ⟨457, true, (3563/25000)⟩⟩, ⟨.polynomial 11, [69, 60, 68, 12, 19], ⟨157, true, (14003/100000)⟩⟩, ⟨.polynomial 56, [69, 40, 15, 61, 20], ⟨578, true, (153019/1000000)⟩⟩, ⟨.polynomial 92, [24, 64, 47, 69, 36], ⟨14, true, (349963/1000000)⟩⟩]
def state58 : List Endpoint := [⟨14, true, (349963/1000000)⟩, ⟨578, true, (153019/1000000)⟩, ⟨157, true, (14003/100000)⟩, ⟨457, true, (3563/25000)⟩, ⟨357, true, (183829/1000000)⟩, ⟨148, true, (17081/100000)⟩, ⟨248, true, (3909/25000)⟩, ⟨48, true, (169213/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 93, [34, 4, 33, 71, 21], ⟨57, true, (68007/500000)⟩⟩, ⟨.polynomial 73, [34, 66, 49, 42, 38], ⟨47, true, (643/3125)⟩⟩, ⟨.polynomial 74, [74, 80, 16, 86, 19, 27, 63], ⟨128, true, (104083/250000)⟩⟩, ⟨.polynomial 95, [73, 2, 68, 29, 44, 31, 61], ⟨137, true, (9283/40000)⟩⟩, ⟨.polynomial 75, [70, 37, 12, 2, 73, 3, 42], ⟨345, true, (91879/500000)⟩⟩, ⟨.polynomial 13, [30, 54, 73, 87, 84, 77, 60], ⟨16, true, (297363/1000000)⟩⟩, ⟨.polynomial 14, [76, 55, 74, 24, 17, 78, 61], ⟨146, true, (318539/1000000)⟩⟩, ⟨.polynomial 57, [72, 24, 42, 79, 12, 78, 61], ⟨178, true, (427/3125)⟩⟩]
def state59 : List Endpoint := [⟨178, true, (427/3125)⟩, ⟨146, true, (318539/1000000)⟩, ⟨16, true, (297363/1000000)⟩, ⟨345, true, (91879/500000)⟩, ⟨137, true, (9283/40000)⟩, ⟨128, true, (104083/250000)⟩, ⟨47, true, (643/3125)⟩, ⟨57, true, (68007/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 85, [24, 88, 36, 20, 33, 57, 69], ⟨126, true, (71043/250000)⟩⟩, ⟨.polynomial 96, [9, 13, 74, 35, 57, 4, 54], ⟨47, true, (208201/1000000)⟩⟩, ⟨.polynomial 19, [84, 14, 75, 85, 60, 5, 55], ⟨247, true, (114793/500000)⟩⟩, ⟨.polynomial 97, [59, 78, 3, 90, 42, 79, 47], ⟨18, true, (386419/1000000)⟩⟩, ⟨.polynomial 86, [95, 41, 85, 45, 92, 53, 33], ⟨46, true, (162737/1000000)⟩⟩, ⟨.polynomial 23, [62, 78, 76, 87, 84, 6, 66], ⟨267, true, (1547/8000)⟩⟩, ⟨.polynomial 23, [63, 79, 77, 88, 85, 7, 33], ⟨145, true, (409239/1000000)⟩⟩, ⟨.polynomial 98, [38, 7, 89, 62, 35, 50, 61], ⟨278, true, (274231/1000000)⟩⟩]
def state60 : List Endpoint := [⟨278, true, (274231/1000000)⟩, ⟨145, true, (409239/1000000)⟩, ⟨267, true, (1547/8000)⟩, ⟨46, true, (162737/1000000)⟩, ⟨18, true, (386419/1000000)⟩, ⟨247, true, (114793/500000)⟩, ⟨47, true, (208201/1000000)⟩, ⟨126, true, (71043/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨278, true, (274231/1000000)⟩, ⟨145, true, (409239/1000000)⟩, ⟨267, true, (1547/8000)⟩, ⟨46, true, (162737/1000000)⟩, ⟨18, true, (386419/1000000)⟩, ⟨247, true, (114793/500000)⟩, ⟨47, true, (208201/1000000)⟩, ⟨126, true, (71043/250000)⟩, ⟨178, true, (427/3125)⟩, ⟨16, true, (297363/1000000)⟩, ⟨345, true, (91879/500000)⟩, ⟨137, true, (9283/40000)⟩, ⟨128, true, (104083/250000)⟩, ⟨57, true, (68007/500000)⟩, ⟨578, true, (153019/1000000)⟩, ⟨157, true, (14003/100000)⟩, ⟨457, true, (3563/25000)⟩, ⟨357, true, (183829/1000000)⟩, ⟨148, true, (17081/100000)⟩, ⟨248, true, (3909/25000)⟩, ⟨48, true, (169213/1000000)⟩, ⟨358, true, (19743/125000)⟩, ⟨356, true, (205391/1000000)⟩, ⟨138, true, (257907/1000000)⟩, ⟨346, true, (28229/250000)⟩, ⟨236, true, (19033/200000)⟩, ⟨28, true, (3567/31250)⟩, ⟨15, true, (32597/200000)⟩, ⟨367, true, (116071/1000000)⟩, ⟨237, true, (203521/500000)⟩, ⟨78, true, (269963/1000000)⟩, ⟨67, true, (12129/50000)⟩, ⟨37, true, (458553/1000000)⟩, ⟨367, false, (29171/200000)⟩, ⟨137, false, (94359/250000)⟩, ⟨67, false, (4059/12500)⟩, ⟨37, false, (534213/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 44, 45, 46, 47, 48, 49, 52, 53, 55, 56, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 25, [62, 3, 24], ⟨34, true, (368653/1000000)⟩⟩, ⟨.polynomial 78, [33, 14, 18], ⟨35, true, (194599/250000)⟩⟩, ⟨.polynomial 78, [46, 34, 19], ⟨57, false, (234113/1000000)⟩⟩, ⟨.polynomial 27, [65, 12, 54], ⟨13, true, (483363/1000000)⟩⟩, ⟨.polynomial 99, [10, 17, 20], ⟨45, true, (97347/200000)⟩⟩, ⟨.polynomial 60, [18, 36, 51], ⟨56, true, (235797/500000)⟩⟩, ⟨.polynomial 61, [19, 36, 20], ⟨58, true, (139749/250000)⟩⟩, ⟨.polynomial 79, [32, 63, 31], ⟨234, true, (301081/1000000)⟩⟩]
def state61 : List Endpoint := [⟨234, true, (301081/1000000)⟩, ⟨58, true, (139749/250000)⟩, ⟨56, true, (235797/500000)⟩, ⟨45, true, (97347/200000)⟩, ⟨13, true, (483363/1000000)⟩, ⟨57, false, (234113/1000000)⟩, ⟨35, true, (194599/250000)⟩, ⟨34, true, (368653/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 62, [46, 37, 25], ⟨257, false, (81059/500000)⟩⟩, ⟨.polynomial 62, [47, 63, 26], ⟨237, false, (1488/3125)⟩⟩, ⟨.polynomial 28, [35, 17, 61], ⟨123, true, (472337/1000000)⟩⟩, ⟨.polynomial 100, [0, 1, 22], ⟨127, true, (57063/250000)⟩⟩, ⟨.polynomial 30, [17, 66, 28], ⟨245, true, (232553/500000)⟩⟩, ⟨.polynomial 31, [67, 15, 59], ⟨256, true, (607/1600)⟩⟩, ⟨.polynomial 88, [68, 14, 28], ⟨258, true, (2081/4000)⟩⟩, ⟨.polynomial 32, [32, 26, 30], ⟨135, true, (277967/500000)⟩⟩]
def state62 : List Endpoint := [⟨135, true, (277967/500000)⟩, ⟨258, true, (2081/4000)⟩, ⟨256, true, (607/1600)⟩, ⟨245, true, (232553/500000)⟩, ⟨127, true, (57063/250000)⟩, ⟨123, true, (472337/1000000)⟩, ⟨237, false, (1488/3125)⟩, ⟨257, false, (81059/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 101, [67, 27, 49], ⟨167, true, (8961/50000)⟩⟩, ⟨.polynomial 81, [32, 63, 0], ⟨156, true, (1649/4000)⟩⟩, ⟨.polynomial 33, [33, 32, 26], ⟨158, true, (429689/1000000)⟩⟩, ⟨.polynomial 63, [28, 54], ⟨17, true, (101487/500000)⟩⟩, ⟨.polynomial 89, [43, 54], ⟨378, true, (2543/15625)⟩⟩, ⟨.polynomial 64, [22], ⟨134, false, (590761/1000000)⟩⟩, ⟨.polynomial 36, [32], ⟨135, false, (408121/500000)⟩⟩, ⟨.polynomial 36, [7], ⟨345, false, (222033/500000)⟩⟩]
def state63 : List Endpoint := [⟨345, false, (222033/500000)⟩, ⟨135, false, (408121/500000)⟩, ⟨134, false, (590761/1000000)⟩, ⟨378, true, (2543/15625)⟩, ⟨17, true, (101487/500000)⟩, ⟨158, true, (429689/1000000)⟩, ⟨156, true, (1649/4000)⟩, ⟨167, true, (8961/50000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [68, 46, 18, 86, 91, 82], ⟨236, true, (95429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [68, 76, 34, 87, 24, 78], ⟨346, true, (7099/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [69, 77, 35, 88, 21, 36, 27], ⟨456, true, (258223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [70, 78, 36, 89, 67, 4], ⟨156, false, (679207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [71, 79, 37, 90, 21, 49, 9], ⟨568, true, (63187/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [65, 57, 60, 91, 73, 26], ⟨56, false, (35889/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,5, false⟩, [66, 58, 61, 92, 95, 68, 21], ⟨256, false, (45161/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,5, false⟩, [1, 77, 62, 44, 96, 0], ⟨257, false, (32333/200000)⟩⟩]
def state64 : List Endpoint := [⟨257, false, (32333/200000)⟩, ⟨256, false, (45161/100000)⟩, ⟨56, false, (35889/62500)⟩, ⟨568, true, (63187/250000)⟩, ⟨156, false, (679207/1000000)⟩, ⟨456, true, (258223/1000000)⟩, ⟨346, true, (7099/62500)⟩, ⟨236, true, (95429/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [2, 78, 63, 45, 31, 42, 6], ⟨347, true, (184539/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [71, 55, 19, 8, 97, 29, 60], ⟨16, true, (18659/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [72, 56, 20, 9, 72], ⟨356, false, (55637/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [73, 52, 89, 64, 102, 79], ⟨37, false, (106311/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,3, true⟩, [26, 64, 38, 11, 103, 0], ⟨36, false, (163439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, false⟩, [27, 65, 39, 12, 75, 5], ⟨256, false, (450927/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, false⟩, [28, 66, 40, 13, 96, 55], ⟨356, true, (103007/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,3, true⟩, [1, 85, 41, 93, 106, 83, 2], ⟨37, false, (529483/1000000)⟩⟩]
def state65 : List Endpoint := [⟨37, false, (529483/1000000)⟩, ⟨356, true, (103007/500000)⟩, ⟨256, false, (450927/1000000)⟩, ⟨36, false, (163439/1000000)⟩, ⟨37, false, (106311/200000)⟩, ⟨356, false, (55637/200000)⟩, ⟨16, true, (18659/62500)⟩, ⟨347, true, (184539/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨37, false, (529483/1000000)⟩, ⟨356, true, (103007/500000)⟩, ⟨256, false, (450927/1000000)⟩, ⟨356, false, (55637/200000)⟩, ⟨16, true, (18659/62500)⟩, ⟨347, true, (184539/1000000)⟩, ⟨56, false, (35889/62500)⟩, ⟨568, true, (63187/250000)⟩, ⟨156, false, (679207/1000000)⟩, ⟨456, true, (258223/1000000)⟩, ⟨346, true, (7099/62500)⟩, ⟨236, true, (95429/1000000)⟩, ⟨345, false, (222033/500000)⟩, ⟨135, false, (408121/500000)⟩, ⟨134, false, (590761/1000000)⟩, ⟨378, true, (2543/15625)⟩, ⟨17, true, (101487/500000)⟩, ⟨156, true, (1649/4000)⟩, ⟨167, true, (8961/50000)⟩, ⟨258, true, (2081/4000)⟩, ⟨256, true, (607/1600)⟩, ⟨245, true, (232553/500000)⟩, ⟨127, true, (57063/250000)⟩, ⟨123, true, (472337/1000000)⟩, ⟨234, true, (301081/1000000)⟩, ⟨58, true, (139749/250000)⟩, ⟨56, true, (235797/500000)⟩, ⟨13, true, (483363/1000000)⟩, ⟨35, true, (194599/250000)⟩, ⟨34, true, (368653/1000000)⟩, ⟨145, true, (409239/1000000)⟩, ⟨267, true, (1547/8000)⟩, ⟨46, true, (162737/1000000)⟩, ⟨18, true, (386419/1000000)⟩, ⟨247, true, (114793/500000)⟩, ⟨47, true, (208201/1000000)⟩, ⟨126, true, (71043/250000)⟩, ⟨345, true, (91879/500000)⟩, ⟨137, true, (9283/40000)⟩, ⟨128, true, (104083/250000)⟩, ⟨57, true, (68007/500000)⟩, ⟨148, true, (17081/100000)⟩, ⟨248, true, (3909/25000)⟩, ⟨48, true, (169213/1000000)⟩, ⟨28, true, (3567/31250)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 32, 33, 34, 36, 38, 39, 41, 42, 43, 44, 45, 46, 47, 50, 51, 52, 53, 58, 59, 60, 66, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 0,4, true⟩, [2, 53, 31, 61, 73, 48, 32], ⟨47, false, (338687/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,6, true⟩, [3, 54, 32, 62, 71, 7], ⟨67, false, (159093/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,8, true⟩, [4, 55, 33, 63, 46, 49, 68], ⟨78, false, (472233/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,5, false⟩, [5, 56, 34, 64, 68, 4], ⟨357, true, (9281/50000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,1, false⟩, [6, 57, 35, 65, 27, 17, 62], ⟨137, false, (4537/12500)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,6, false⟩, [7, 58, 36, 66, 16, 8], ⟨367, false, (143757/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [8, 59, 37, 67, 27, 15], ⟨457, true, (7459/50000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [9, 60, 38, 68, 69, 24], ⟨157, true, (143367/1000000)⟩⟩]
def state66 : List Endpoint := [⟨157, true, (143367/1000000)⟩, ⟨457, true, (7459/50000)⟩, ⟨367, false, (143757/1000000)⟩, ⟨137, false, (4537/12500)⟩, ⟨357, true, (9281/50000)⟩, ⟨78, false, (472233/1000000)⟩, ⟨67, false, (159093/500000)⟩, ⟨47, false, (338687/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [10, 61, 39, 69, 27, 15], ⟨578, true, (2491/15625)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 1,6, true⟩, [11, 62, 40, 70, 45, 17], ⟨167, false, (170219/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [23, 2, 48, 6, 69, 66, 51], ⟨478, true, (55347/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [56, 3, 66, 4, 84, 83, 82], ⟨27, true, (121431/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [57, 4, 67, 5, 41, 40, 39], ⟨37, true, (116701/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [58, 5, 68, 6, 45, 39, 17], ⟨67, true, (49961/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [59, 6, 69, 7, 57, 39, 47], ⟨78, true, (72811/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [60, 7, 70, 8, 39, 80, 38], ⟨237, true, (205723/500000)⟩⟩]
def state67 : List Endpoint := [⟨237, true, (205723/500000)⟩, ⟨78, true, (72811/250000)⟩, ⟨67, true, (49961/200000)⟩, ⟨37, true, (116701/250000)⟩, ⟨27, true, (121431/1000000)⟩, ⟨478, true, (55347/500000)⟩, ⟨167, false, (170219/500000)⟩, ⟨578, true, (2491/15625)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [61, 8, 71, 9, 58, 35, 55], ⟨278, true, (285451/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [62, 9, 72, 10, 27, 18, 75], ⟨367, true, (116927/1000000)⟩⟩, ⟨.polynomial 83, [22, 24], ⟨15, true, (82851/500000)⟩⟩, ⟨.polynomial 39, [88, 51, 29], ⟨34, true, (369321/1000000)⟩⟩, ⟨.polynomial 65, [7, 60, 16], ⟨35, true, (394219/500000)⟩⟩, ⟨.polynomial 40, [90, 25, 79], ⟨13, true, (7571/15625)⟩⟩, ⟨.polynomial 41, [57, 62, 15], ⟨45, true, (98679/200000)⟩⟩, ⟨.polynomial 102, [63, 9, 76], ⟨56, true, (478819/1000000)⟩⟩]
def state68 : List Endpoint := [⟨56, true, (478819/1000000)⟩, ⟨45, true, (98679/200000)⟩, ⟨13, true, (7571/15625)⟩, ⟨35, true, (394219/500000)⟩, ⟨34, true, (369321/1000000)⟩, ⟨15, true, (82851/500000)⟩, ⟨367, true, (116927/1000000)⟩, ⟨278, true, (285451/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 67, [64, 9, 15], ⟨58, true, (293341/500000)⟩⟩, ⟨.polynomial 1, [71, 86, 21], ⟨237, false, (474369/1000000)⟩⟩, ⟨.polynomial 1, [72, 10, 87], ⟨357, false, (248543/1000000)⟩⟩, ⟨.polynomial 44, [1, 38, 9], ⟨267, false, (262013/1000000)⟩⟩, ⟨.polynomial 45, [62, 89, 21], ⟨245, true, (235883/500000)⟩⟩, ⟨.polynomial 84, [90, 12, 20], ⟨258, true, (4303/8000)⟩⟩, ⟨.polynomial 46, [26, 68, 22], ⟨135, true, (280531/500000)⟩⟩, ⟨.polynomial 47, [23, 84, 49], ⟨156, true, (415587/1000000)⟩⟩]
def state69 : List Endpoint := [⟨156, true, (415587/1000000)⟩, ⟨135, true, (280531/500000)⟩, ⟨258, true, (4303/8000)⟩, ⟨245, true, (235883/500000)⟩, ⟨267, false, (262013/1000000)⟩, ⟨357, false, (248543/1000000)⟩, ⟨237, false, (474369/1000000)⟩, ⟨58, true, (293341/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 91, [104, 98, 102, 7, 38], ⟨28, true, (121039/1000000)⟩⟩, ⟨.polynomial 69, [107, 34, 102, 98, 84], ⟨236, true, (19099/200000)⟩⟩, ⟨.polynomial 103, [14, 16, 103, 39, 34], ⟨346, true, (113971/1000000)⟩⟩, ⟨.polynomial 104, [13, 50, 103, 73, 35], ⟨138, true, (10849/40000)⟩⟩, ⟨.polynomial 49, [101, 18, 2, 32, 10], ⟨356, true, (20843/100000)⟩⟩, ⟨.polynomial 71, [74, 1, 96, 6, 51], ⟨358, true, (17269/100000)⟩⟩, ⟨.polynomial 50, [18, 94, 15, 97, 50], ⟨48, true, (180677/1000000)⟩⟩, ⟨.polynomial 7, [99, 95, 98, 69, 51], ⟨148, true, (177313/1000000)⟩⟩]
def state70 : List Endpoint := [⟨148, true, (177313/1000000)⟩, ⟨48, true, (180677/1000000)⟩, ⟨358, true, (17269/100000)⟩, ⟨356, true, (20843/100000)⟩, ⟨138, true, (10849/40000)⟩, ⟨346, true, (113971/1000000)⟩, ⟨236, true, (19099/200000)⟩, ⟨28, true, (121039/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨148, true, (177313/1000000)⟩, ⟨48, true, (180677/1000000)⟩, ⟨358, true, (17269/100000)⟩, ⟨356, true, (20843/100000)⟩, ⟨138, true, (10849/40000)⟩, ⟨346, true, (113971/1000000)⟩, ⟨236, true, (19099/200000)⟩, ⟨28, true, (121039/1000000)⟩, ⟨156, true, (415587/1000000)⟩, ⟨135, true, (280531/500000)⟩, ⟨258, true, (4303/8000)⟩, ⟨245, true, (235883/500000)⟩, ⟨267, false, (262013/1000000)⟩, ⟨357, false, (248543/1000000)⟩, ⟨237, false, (474369/1000000)⟩, ⟨56, true, (478819/1000000)⟩, ⟨13, true, (7571/15625)⟩, ⟨35, true, (394219/500000)⟩, ⟨34, true, (369321/1000000)⟩, ⟨15, true, (82851/500000)⟩, ⟨367, true, (116927/1000000)⟩, ⟨237, true, (205723/500000)⟩, ⟨78, true, (72811/250000)⟩, ⟨67, true, (49961/200000)⟩, ⟨37, true, (116701/250000)⟩, ⟨27, true, (121431/1000000)⟩, ⟨478, true, (55347/500000)⟩, ⟨167, false, (170219/500000)⟩, ⟨367, false, (143757/1000000)⟩, ⟨137, false, (4537/12500)⟩, ⟨78, false, (472233/1000000)⟩, ⟨67, false, (159093/500000)⟩, ⟨47, false, (338687/1000000)⟩, ⟨37, false, (529483/1000000)⟩, ⟨256, false, (450927/1000000)⟩, ⟨356, false, (55637/200000)⟩, ⟨347, true, (184539/1000000)⟩, ⟨568, true, (63187/250000)⟩, ⟨456, true, (258223/1000000)⟩, ⟨135, false, (408121/500000)⟩, ⟨378, true, (2543/15625)⟩, ⟨17, true, (101487/500000)⟩, ⟨167, true, (8961/50000)⟩, ⟨256, true, (607/1600)⟩, ⟨127, true, (57063/250000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 34, 35, 37, 38, 39, 40, 42, 43, 45, 47, 49, 53, 55, 56, 58, 60, 62, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 10, [65, 53, 61, 3, 34], ⟨357, true, (93059/500000)⟩⟩, ⟨.polynomial 55, [12, 54, 62, 39, 35], ⟨457, true, (75277/500000)⟩⟩, ⟨.polynomial 56, [63, 39, 12, 55, 36], ⟨578, true, (163059/1000000)⟩⟩, ⟨.polynomial 92, [19, 58, 44, 63, 32], ⟨14, true, (73753/200000)⟩⟩, ⟨.polynomial 105, [73, 12, 19, 62, 39], ⟨16, true, (4672/15625)⟩⟩, ⟨.polynomial 93, [30, 4, 29, 66, 19], ⟨57, true, (3479/25000)⟩⟩, ⟨.polynomial 73, [30, 61, 47, 42, 35], ⟨47, true, (44561/200000)⟩⟩, ⟨.polynomial 106, [31, 33, 0, 47, 37], ⟨347, true, (186209/1000000)⟩⟩]
def state71 : List Endpoint := [⟨347, true, (186209/1000000)⟩, ⟨47, true, (44561/200000)⟩, ⟨57, true, (3479/25000)⟩, ⟨16, true, (4672/15625)⟩, ⟨14, true, (73753/200000)⟩, ⟨578, true, (163059/1000000)⟩, ⟨457, true, (75277/500000)⟩, ⟨357, true, (93059/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 107, [32, 61, 2, 28, 39], ⟨357, true, (23447/125000)⟩⟩, ⟨.polynomial 108, [50, 35, 31, 64, 41], ⟨178, true, (146311/1000000)⟩⟩, ⟨.polynomial 109, [31, 63, 71, 30, 23], ⟨267, true, (98853/500000)⟩⟩, ⟨.polynomial 110, [72, 53, 55, 64, 23], ⟨157, true, (144629/1000000)⟩⟩, ⟨.polynomial 75, [68, 36, 14, 5, 71, 6, 42], ⟨345, true, (200813/1000000)⟩⟩, ⟨.polynomial 14, [73, 56, 71, 24, 18, 75, 59], ⟨146, true, (321467/1000000)⟩⟩, ⟨.polynomial 85, [23, 84, 33, 20, 30, 57, 65], ⟨126, true, (28731/100000)⟩⟩, ⟨.polynomial 96, [11, 6, 70, 32, 56, 2, 54], ⟨47, true, (224511/1000000)⟩⟩]
def state72 : List Endpoint := [⟨47, true, (224511/1000000)⟩, ⟨126, true, (28731/100000)⟩, ⟨146, true, (321467/1000000)⟩, ⟨345, true, (200813/1000000)⟩, ⟨157, true, (144629/1000000)⟩, ⟨267, true, (98853/500000)⟩, ⟨178, true, (146311/1000000)⟩, ⟨357, true, (23447/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 19, [80, 7, 71, 81, 60, 3, 55], ⟨247, true, (121907/500000)⟩⟩, ⟨.polynomial 97, [58, 74, 7, 86, 39, 75, 45], ⟨18, true, (207187/500000)⟩⟩, ⟨.polynomial 86, [91, 38, 81, 42, 88, 10, 32], ⟨46, true, (83813/500000)⟩⟩, ⟨.polynomial 23, [62, 74, 72, 83, 80, 5, 31], ⟨145, true, (208239/500000)⟩⟩, ⟨.polynomial 111, [37, 46, 22, 4, 88, 18, 67], ⟨347, true, (19173/100000)⟩⟩, ⟨.polynomial 112, [39, 9, 8, 62, 38, 76, 69], ⟨137, true, (3793/15625)⟩⟩, ⟨.polynomial 113, [41, 74, 76, 45, 89, 75, 49], ⟨59, true, (4341/31250)⟩⟩, ⟨.polynomial 25, [92, 4, 28], ⟨34, true, (374597/1000000)⟩⟩]
def state73 : List Endpoint := [⟨34, true, (374597/1000000)⟩, ⟨59, true, (4341/31250)⟩, ⟨137, true, (3793/15625)⟩, ⟨347, true, (19173/100000)⟩, ⟨145, true, (208239/500000)⟩, ⟨46, true, (83813/500000)⟩, ⟨18, true, (207187/500000)⟩, ⟨247, true, (121907/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨34, true, (374597/1000000)⟩, ⟨59, true, (4341/31250)⟩, ⟨137, true, (3793/15625)⟩, ⟨347, true, (19173/100000)⟩, ⟨145, true, (208239/500000)⟩, ⟨46, true, (83813/500000)⟩, ⟨18, true, (207187/500000)⟩, ⟨247, true, (121907/500000)⟩, ⟨47, true, (224511/1000000)⟩, ⟨126, true, (28731/100000)⟩, ⟨345, true, (200813/1000000)⟩, ⟨157, true, (144629/1000000)⟩, ⟨267, true, (98853/500000)⟩, ⟨357, true, (23447/125000)⟩, ⟨57, true, (3479/25000)⟩, ⟨16, true, (4672/15625)⟩, ⟨578, true, (163059/1000000)⟩, ⟨457, true, (75277/500000)⟩, ⟨148, true, (177313/1000000)⟩, ⟨48, true, (180677/1000000)⟩, ⟨356, true, (20843/100000)⟩, ⟨138, true, (10849/40000)⟩, ⟨346, true, (113971/1000000)⟩, ⟨236, true, (19099/200000)⟩, ⟨28, true, (121039/1000000)⟩, ⟨135, true, (280531/500000)⟩, ⟨13, true, (7571/15625)⟩, ⟨367, true, (116927/1000000)⟩, ⟨237, true, (205723/500000)⟩, ⟨78, true, (72811/250000)⟩, ⟨67, true, (49961/200000)⟩, ⟨37, true, (116701/250000)⟩, ⟨367, false, (143757/1000000)⟩, ⟨137, false, (4537/12500)⟩, ⟨67, false, (159093/500000)⟩, ⟨37, false, (529483/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 18, 19, 21, 22, 24, 25, 27, 28, 29, 30, 31, 33, 40, 44, 45, 46, 47, 48, 52, 53, 55, 57, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 114, [42, 26, 25], ⟨15, true, (169111/1000000)⟩⟩, ⟨.polynomial 78, [32, 15, 14], ⟨35, true, (39677/50000)⟩⟩, ⟨.polynomial 78, [44, 33, 15], ⟨57, false, (44423/200000)⟩⟩, ⟨.polynomial 27, [60, 18, 49], ⟨13, true, (30313/62500)⟩⟩, ⟨.polynomial 99, [12, 18, 21], ⟨45, true, (20569/40000)⟩⟩, ⟨.polynomial 60, [19, 35, 48], ⟨56, true, (96393/200000)⟩⟩, ⟨.polynomial 61, [20, 35, 22], ⟨58, true, (593463/1000000)⟩⟩, ⟨.polynomial 79, [30, 58, 29], ⟨234, true, (151233/500000)⟩⟩]
def state74 : List Endpoint := [⟨234, true, (151233/500000)⟩, ⟨58, true, (593463/1000000)⟩, ⟨56, true, (96393/200000)⟩, ⟨45, true, (20569/40000)⟩, ⟨13, true, (30313/62500)⟩, ⟨57, false, (44423/200000)⟩, ⟨35, true, (39677/50000)⟩, ⟨15, true, (169111/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 62, [45, 36, 21], ⟨257, false, (153967/1000000)⟩⟩, ⟨.polynomial 62, [46, 58, 22], ⟨237, false, (472413/1000000)⟩⟩, ⟨.polynomial 28, [33, 19, 56], ⟨123, true, (95161/200000)⟩⟩, ⟨.polynomial 100, [0, 1, 13], ⟨127, true, (3846/15625)⟩⟩, ⟨.polynomial 30, [19, 61, 29], ⟨245, true, (60921/125000)⟩⟩, ⟨.polynomial 31, [62, 25, 56], ⟨256, true, (191853/500000)⟩⟩, ⟨.polynomial 32, [27, 16, 25], ⟨135, true, (574957/1000000)⟩⟩, ⟨.polynomial 101, [61, 17, 47], ⟨167, true, (38399/200000)⟩⟩]
def state75 : List Endpoint := [⟨167, true, (38399/200000)⟩, ⟨135, true, (574957/1000000)⟩, ⟨256, true, (191853/500000)⟩, ⟨245, true, (60921/125000)⟩, ⟨127, true, (3846/15625)⟩, ⟨123, true, (95161/200000)⟩, ⟨237, false, (472413/1000000)⟩, ⟨257, false, (153967/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 81, [27, 59, 0], ⟨156, true, (53703/125000)⟩⟩, ⟨.polynomial 63, [32, 51], ⟨17, true, (103003/500000)⟩⟩, ⟨.polynomial 89, [39, 51], ⟨378, true, (87497/500000)⟩⟩, ⟨.polynomial 64, [23], ⟨134, false, (291761/500000)⟩⟩, ⟨.polynomial 36, [30], ⟨135, false, (799187/1000000)⟩⟩, ⟨.polynomial 36, [6], ⟨345, false, (425043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 2,3, false⟩, [64, 42, 16, 79, 84, 75], ⟨236, true, (95751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [64, 69, 38, 80, 18, 33, 27], ⟨456, true, (55073/200000)⟩⟩]
def state76 : List Endpoint := [⟨456, true, (55073/200000)⟩, ⟨236, true, (95751/1000000)⟩, ⟨345, false, (425043/1000000)⟩, ⟨135, false, (799187/1000000)⟩, ⟨134, false, (291761/500000)⟩, ⟨378, true, (87497/500000)⟩, ⟨17, true, (103003/500000)⟩, ⟨156, true, (53703/125000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [65, 70, 39, 81, 43, 71, 42], ⟨468, true, (23447/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [60, 52, 55, 82, 67, 22], ⟨56, false, (567999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,5, false⟩, [61, 53, 56, 83, 86, 63, 17], ⟨256, false, (446009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [62, 54, 57, 84, 27, 30], ⟨346, true, (116399/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,5, false⟩, [2, 71, 58, 42, 88, 1], ⟨257, false, (75261/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [3, 72, 59, 43, 29, 39, 1], ⟨347, true, (195799/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [4, 73, 60, 44, 49, 75, 5], ⟨478, true, (113293/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [68, 51, 17, 8, 90, 27, 30], ⟨16, true, (75609/250000)⟩⟩]
def state77 : List Endpoint := [⟨16, true, (75609/250000)⟩, ⟨478, true, (113293/1000000)⟩, ⟨347, true, (195799/1000000)⟩, ⟨257, false, (75261/500000)⟩, ⟨346, true, (116399/1000000)⟩, ⟨256, false, (446009/1000000)⟩, ⟨56, false, (567999/1000000)⟩, ⟨468, true, (23447/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 3,5, true⟩, [69, 52, 18, 9, 69], ⟨356, false, (68383/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [70, 46, 82, 61, 95, 75], ⟨37, false, (526731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,3, true⟩, [24, 61, 46, 11, 96, 0], ⟨36, false, (19113/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, false⟩, [25, 62, 47, 12, 72, 6], ⟨256, false, (222253/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, false⟩, [26, 63, 48, 13, 89, 49], ⟨356, true, (20979/100000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,3, true⟩, [1, 80, 49, 86, 99, 79, 2], ⟨37, false, (261133/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,4, true⟩, [2, 81, 50, 87, 99, 77, 43], ⟨47, false, (332589/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,8, true⟩, [3, 82, 51, 88, 63, 77, 93], ⟨78, false, (464951/1000000)⟩⟩]
def state78 : List Endpoint := [⟨78, false, (464951/1000000)⟩, ⟨47, false, (332589/1000000)⟩, ⟨37, false, (261133/500000)⟩, ⟨356, true, (20979/100000)⟩, ⟨256, false, (222253/500000)⟩, ⟨36, false, (19113/125000)⟩, ⟨37, false, (526731/1000000)⟩, ⟨356, false, (68383/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨78, false, (464951/1000000)⟩, ⟨47, false, (332589/1000000)⟩, ⟨37, false, (261133/500000)⟩, ⟨356, true, (20979/100000)⟩, ⟨256, false, (222253/500000)⟩, ⟨356, false, (68383/250000)⟩, ⟨16, true, (75609/250000)⟩, ⟨478, true, (113293/1000000)⟩, ⟨347, true, (195799/1000000)⟩, ⟨346, true, (116399/1000000)⟩, ⟨56, false, (567999/1000000)⟩, ⟨456, true, (55073/200000)⟩, ⟨236, true, (95751/1000000)⟩, ⟨345, false, (425043/1000000)⟩, ⟨135, false, (799187/1000000)⟩, ⟨134, false, (291761/500000)⟩, ⟨378, true, (87497/500000)⟩, ⟨17, true, (103003/500000)⟩, ⟨156, true, (53703/125000)⟩, ⟨167, true, (38399/200000)⟩, ⟨256, true, (191853/500000)⟩, ⟨245, true, (60921/125000)⟩, ⟨127, true, (3846/15625)⟩, ⟨123, true, (95161/200000)⟩, ⟨234, true, (151233/500000)⟩, ⟨58, true, (593463/1000000)⟩, ⟨56, true, (96393/200000)⟩, ⟨13, true, (30313/62500)⟩, ⟨35, true, (39677/50000)⟩, ⟨34, true, (374597/1000000)⟩, ⟨59, true, (4341/31250)⟩, ⟨137, true, (3793/15625)⟩, ⟨145, true, (208239/500000)⟩, ⟨46, true, (83813/500000)⟩, ⟨18, true, (207187/500000)⟩, ⟨247, true, (121907/500000)⟩, ⟨47, true, (224511/1000000)⟩, ⟨126, true, (28731/100000)⟩, ⟨345, true, (200813/1000000)⟩, ⟨267, true, (98853/500000)⟩, ⟨57, true, (3479/25000)⟩, ⟨48, true, (180677/1000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 32, 33, 34, 36, 38, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 52, 54, 59, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 3,5, false⟩, [4, 48, 39, 54, 58, 3], ⟨357, true, (189091/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,1, false⟩, [5, 49, 40, 55, 24, 15, 52], ⟨137, false, (43221/125000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,6, false⟩, [6, 50, 41, 56, 14, 7], ⟨367, false, (69521/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [7, 51, 42, 57, 24, 14], ⟨457, true, (159579/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [8, 52, 43, 58, 59, 22], ⟨157, true, (149073/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [47, 0, 54, 1, 71, 70, 69], ⟨27, true, (122117/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 1, 55, 2, 35, 34, 33], ⟨37, true, (47517/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 2, 56, 3, 40, 33, 13], ⟨67, true, (64457/250000)⟩⟩]
def state79 : List Endpoint := [⟨67, true, (64457/250000)⟩, ⟨37, true, (47517/100000)⟩, ⟨27, true, (122117/1000000)⟩, ⟨157, true, (149073/1000000)⟩, ⟨457, true, (159579/1000000)⟩, ⟨367, false, (69521/500000)⟩, ⟨137, false, (43221/125000)⟩, ⟨357, true, (189091/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [50, 3, 57, 4, 49, 33, 42], ⟨78, true, (315203/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [51, 4, 58, 5, 33, 67, 32], ⟨237, true, (208179/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [52, 5, 59, 6, 19, 13, 61], ⟨367, true, (59253/500000)⟩⟩, ⟨.polynomial 39, [73, 44, 20], ⟨34, true, (15081/40000)⟩⟩, ⟨.polynomial 65, [5, 52, 11], ⟨35, true, (803421/1000000)⟩⟩, ⟨.polynomial 40, [75, 19, 64], ⟨13, true, (122109/250000)⟩⟩, ⟨.polynomial 66, [16, 76, 3], ⟨67, false, (7769/25000)⟩⟩, ⟨.polynomial 41, [51, 55, 11], ⟨45, true, (2093/4000)⟩⟩]
def state80 : List Endpoint := [⟨45, true, (2093/4000)⟩, ⟨67, false, (7769/25000)⟩, ⟨13, true, (122109/250000)⟩, ⟨35, true, (803421/1000000)⟩, ⟨34, true, (15081/40000)⟩, ⟨367, true, (59253/500000)⟩, ⟨237, true, (208179/500000)⟩, ⟨78, true, (315203/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 102, [56, 8, 64], ⟨56, true, (122497/250000)⟩⟩, ⟨.polynomial 1, [7, 71, 16], ⟨235, true, (698449/1000000)⟩⟩, ⟨.polynomial 1, [61, 72, 17], ⟨237, false, (235449/500000)⟩⟩, ⟨.polynomial 1, [62, 9, 73], ⟨357, false, (243631/1000000)⟩⟩, ⟨.polynomial 43, [32, 57, 71], ⟨123, true, (476061/1000000)⟩⟩, ⟨.polynomial 44, [2, 33, 10], ⟨267, false, (256641/1000000)⟩⟩, ⟨.polynomial 45, [57, 76, 18], ⟨245, true, (496393/1000000)⟩⟩, ⟨.polynomial 46, [22, 54, 18], ⟨135, true, (145229/250000)⟩⟩]
def state81 : List Endpoint := [⟨135, true, (145229/250000)⟩, ⟨245, true, (496393/1000000)⟩, ⟨267, false, (256641/1000000)⟩, ⟨123, true, (476061/1000000)⟩, ⟨357, false, (243631/1000000)⟩, ⟨237, false, (235449/500000)⟩, ⟨235, true, (698449/1000000)⟩, ⟨56, true, (122497/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 47, [19, 72, 43], ⟨156, true, (108517/250000)⟩⟩, ⟨.polynomial 115, [88, 16, 19, 84, 10], ⟨28, true, (1047/8000)⟩⟩, ⟨.polynomial 2, [13, 86, 12, 56, 72], ⟨15, true, (34059/200000)⟩⟩, ⟨.polynomial 103, [15, 16, 89, 35, 29], ⟨346, true, (24083/200000)⟩⟩, ⟨.polynomial 116, [15, 17, 90, 27, 30], ⟨356, true, (215973/1000000)⟩⟩, ⟨.polynomial 104, [15, 45, 90, 60, 31], ⟨138, true, (293339/1000000)⟩⟩, ⟨.polynomial 117, [92, 46, 91, 19, 32], ⟨368, true, (23617/250000)⟩⟩, ⟨.polynomial 71, [69, 1, 83, 7, 46], ⟨358, true, (96767/500000)⟩⟩]
def state82 : List Endpoint := [⟨358, true, (96767/500000)⟩, ⟨368, true, (23617/250000)⟩, ⟨138, true, (293339/1000000)⟩, ⟨356, true, (215973/1000000)⟩, ⟨346, true, (24083/200000)⟩, ⟨15, true, (34059/200000)⟩, ⟨28, true, (1047/8000)⟩, ⟨156, true, (108517/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨358, true, (96767/500000)⟩, ⟨368, true, (23617/250000)⟩, ⟨356, true, (215973/1000000)⟩, ⟨346, true, (24083/200000)⟩, ⟨15, true, (34059/200000)⟩, ⟨28, true, (1047/8000)⟩, ⟨156, true, (108517/250000)⟩, ⟨135, true, (145229/250000)⟩, ⟨245, true, (496393/1000000)⟩, ⟨267, false, (256641/1000000)⟩, ⟨123, true, (476061/1000000)⟩, ⟨357, false, (243631/1000000)⟩, ⟨237, false, (235449/500000)⟩, ⟨235, true, (698449/1000000)⟩, ⟨56, true, (122497/250000)⟩, ⟨45, true, (2093/4000)⟩, ⟨67, false, (7769/25000)⟩, ⟨13, true, (122109/250000)⟩, ⟨35, true, (803421/1000000)⟩, ⟨34, true, (15081/40000)⟩, ⟨367, true, (59253/500000)⟩, ⟨237, true, (208179/500000)⟩, ⟨78, true, (315203/1000000)⟩, ⟨67, true, (64457/250000)⟩, ⟨37, true, (47517/100000)⟩, ⟨27, true, (122117/1000000)⟩, ⟨367, false, (69521/500000)⟩, ⟨137, false, (43221/125000)⟩, ⟨78, false, (464951/1000000)⟩, ⟨47, false, (332589/1000000)⟩, ⟨37, false, (261133/500000)⟩, ⟨256, false, (222253/500000)⟩, ⟨356, false, (68383/250000)⟩, ⟨478, true, (113293/1000000)⟩, ⟨347, true, (195799/1000000)⟩, ⟨56, false, (567999/1000000)⟩, ⟨456, true, (55073/200000)⟩, ⟨345, false, (425043/1000000)⟩, ⟨135, false, (799187/1000000)⟩, ⟨378, true, (87497/500000)⟩, ⟨17, true, (103003/500000)⟩, ⟨167, true, (38399/200000)⟩, ⟨256, true, (191853/500000)⟩, ⟨127, true, (3846/15625)⟩, ⟨145, true, (208239/500000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked83 : references state82 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 34, 36, 37, 39, 40, 42, 43, 45, 46, 48, 49, 51, 52, 54, 64, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 94, 95, 98] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 50, [19, 52, 15, 54, 37], ⟨48, true, (196981/1000000)⟩⟩, ⟨.polynomial 7, [56, 53, 55, 45, 38], ⟨148, true, (186833/1000000)⟩⟩, ⟨.polynomial 10, [15, 52, 58, 4, 33], ⟨357, true, (47829/250000)⟩⟩, ⟨.polynomial 55, [11, 53, 59, 39, 34], ⟨457, true, (161467/1000000)⟩⟩, ⟨.polynomial 92, [21, 55, 44, 59, 31], ⟨14, true, (391983/1000000)⟩⟩, ⟨.polynomial 118, [67, 7, 66, 47, 40], ⟨236, true, (98187/1000000)⟩⟩, ⟨.polynomial 105, [67, 12, 20, 59, 38], ⟨16, true, (4909/15625)⟩⟩, ⟨.polynomial 93, [32, 4, 31, 63, 19], ⟨57, true, (143457/1000000)⟩⟩]
def state83 : List Endpoint := [⟨57, true, (143457/1000000)⟩, ⟨16, true, (4909/15625)⟩, ⟨236, true, (98187/1000000)⟩, ⟨14, true, (391983/1000000)⟩, ⟨457, true, (161467/1000000)⟩, ⟨357, true, (47829/250000)⟩, ⟨148, true, (186833/1000000)⟩, ⟨48, true, (196981/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 73, [32, 59, 48, 42, 35], ⟨47, true, (12223/50000)⟩⟩, ⟨.polynomial 73, [33, 60, 49, 43, 38], ⟨137, true, (254147/1000000)⟩⟩, ⟨.polynomial 73, [39, 37, 34, 61, 44], ⟨17, false, (90409/250000)⟩⟩, ⟨.polynomial 106, [35, 44, 2, 50, 39], ⟨347, true, (20779/100000)⟩⟩, ⟨.polynomial 107, [36, 62, 4, 32, 28], ⟨357, true, (49227/250000)⟩⟩, ⟨.polynomial 108, [53, 46, 35, 64, 42], ⟨178, true, (19789/125000)⟩⟩, ⟨.polynomial 109, [35, 64, 70, 34, 25], ⟨267, true, (20417/100000)⟩⟩, ⟨.polynomial 110, [71, 56, 58, 65, 24], ⟨157, true, (15877/100000)⟩⟩]
def state84 : List Endpoint := [⟨157, true, (15877/100000)⟩, ⟨267, true, (20417/100000)⟩, ⟨178, true, (19789/125000)⟩, ⟨357, true, (49227/250000)⟩, ⟨347, true, (20779/100000)⟩, ⟨17, false, (90409/250000)⟩, ⟨137, true, (254147/1000000)⟩, ⟨47, true, (12223/50000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 119, [6, 76, 2, 77, 55, 9, 32], ⟨138, true, (4693/15625)⟩⟩, ⟨.polynomial 75, [69, 41, 17, 8, 71, 9, 45], ⟨345, true, (225493/1000000)⟩⟩, ⟨.polynomial 14, [73, 60, 71, 26, 21, 75, 64], ⟨146, true, (65889/200000)⟩⟩, ⟨.polynomial 85, [26, 81, 23, 13, 36, 61, 68], ⟨126, true, (294539/1000000)⟩⟩, ⟨.polynomial 96, [15, 7, 71, 38, 60, 2, 58], ⟨47, true, (62049/250000)⟩⟩, ⟨.polynomial 96, [16, 8, 72, 39, 61, 3, 50], ⟨135, true, (298199/500000)⟩⟩, ⟨.polynomial 19, [81, 9, 73, 35, 65, 4, 60], ⟨247, true, (267149/1000000)⟩⟩, ⟨.polynomial 120, [2, 24, 56, 84, 22, 43, 51], ⟨346, true, (24659/200000)⟩⟩]
def state85 : List Endpoint := [⟨346, true, (24659/200000)⟩, ⟨247, true, (267149/1000000)⟩, ⟨135, true, (298199/500000)⟩, ⟨47, true, (62049/250000)⟩, ⟨126, true, (294539/1000000)⟩, ⟨146, true, (65889/200000)⟩, ⟨345, true, (225493/1000000)⟩, ⟨138, true, (4693/15625)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨346, true, (24659/200000)⟩, ⟨247, true, (267149/1000000)⟩, ⟨135, true, (298199/500000)⟩, ⟨47, true, (62049/250000)⟩, ⟨126, true, (294539/1000000)⟩, ⟨146, true, (65889/200000)⟩, ⟨345, true, (225493/1000000)⟩, ⟨138, true, (4693/15625)⟩, ⟨157, true, (15877/100000)⟩, ⟨267, true, (20417/100000)⟩, ⟨357, true, (49227/250000)⟩, ⟨347, true, (20779/100000)⟩, ⟨17, false, (90409/250000)⟩, ⟨57, true, (143457/1000000)⟩, ⟨16, true, (4909/15625)⟩, ⟨236, true, (98187/1000000)⟩, ⟨457, true, (161467/1000000)⟩, ⟨148, true, (186833/1000000)⟩, ⟨48, true, (196981/1000000)⟩, ⟨28, true, (1047/8000)⟩, ⟨267, false, (256641/1000000)⟩, ⟨123, true, (476061/1000000)⟩, ⟨237, false, (235449/500000)⟩, ⟨35, true, (803421/1000000)⟩, ⟨34, true, (15081/40000)⟩, ⟨367, true, (59253/500000)⟩, ⟨237, true, (208179/500000)⟩, ⟨67, true, (64457/250000)⟩, ⟨37, true, (47517/100000)⟩, ⟨367, false, (69521/500000)⟩, ⟨137, false, (43221/125000)⟩, ⟨37, false, (261133/500000)⟩, ⟨17, true, (103003/500000)⟩, ⟨256, true, (191853/500000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 22, 23, 29, 33, 34, 36, 42, 43, 44, 45, 47, 48, 50, 51, 54, 64, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 86, [50, 25, 45, 28, 49, 11, 22], ⟨46, true, (35063/200000)⟩⟩, ⟨.polynomial 23, [34, 41, 40, 47, 45, 6, 21], ⟨145, true, (53707/125000)⟩⟩, ⟨.polynomial 112, [26, 10, 8, 34, 25, 42, 39], ⟨137, true, (65591/250000)⟩⟩, ⟨.polynomial 25, [51, 2, 3], ⟨34, true, (39161/100000)⟩⟩, ⟨.polynomial 78, [32, 17, 14], ⟨35, true, (163107/200000)⟩⟩, ⟨.polynomial 78, [43, 33, 15], ⟨57, false, (204417/1000000)⟩⟩, ⟨.polynomial 27, [54, 20, 48], ⟨13, true, (31261/62500)⟩⟩, ⟨.polynomial 121, [38, 19, 4], ⟨13, false, (310769/500000)⟩⟩]
def state86 : List Endpoint := [⟨13, false, (310769/500000)⟩, ⟨13, true, (31261/62500)⟩, ⟨57, false, (204417/1000000)⟩, ⟨35, true, (163107/200000)⟩, ⟨34, true, (39161/100000)⟩, ⟨137, true, (65591/250000)⟩, ⟨145, true, (53707/125000)⟩, ⟨46, true, (35063/200000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 121, [1, 39, 5], ⟨17, true, (120137/500000)⟩⟩, ⟨.polynomial 99, [12, 22, 25], ⟨45, true, (3457/6250)⟩⟩, ⟨.polynomial 79, [25, 55, 10], ⟨234, true, (157241/500000)⟩⟩, ⟨.polynomial 122, [46, 32, 13], ⟨125, true, (31947/100000)⟩⟩, ⟨.polynomial 62, [38, 56, 22], ⟨235, true, (353133/500000)⟩⟩, ⟨.polynomial 62, [48, 57, 23], ⟨237, false, (463081/1000000)⟩⟩, ⟨.polynomial 28, [29, 18, 56], ⟨123, true, (242863/500000)⟩⟩, ⟨.polynomial 29, [30, 24, 40], ⟨237, true, (420863/1000000)⟩⟩]
def state87 : List Endpoint := [⟨237, true, (420863/1000000)⟩, ⟨123, true, (242863/500000)⟩, ⟨237, false, (463081/1000000)⟩, ⟨235, true, (353133/500000)⟩, ⟨125, true, (31947/100000)⟩, ⟨234, true, (157241/500000)⟩, ⟨45, true, (3457/6250)⟩, ⟨17, true, (120137/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 30, [17, 60, 32], ⟨245, true, (32601/62500)⟩⟩, ⟨.polynomial 101, [59, 14, 46], ⟨167, true, (108161/500000)⟩⟩, ⟨.polynomial 81, [26, 57, 0], ⟨156, true, (117023/250000)⟩⟩, ⟨.polynomial 89, [26, 49], ⟨378, true, (99417/500000)⟩⟩, ⟨.polynomial 36, [26], ⟨135, false, (774507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, false⟩, [59, 31, 34, 49, 17, 27], ⟨347, true, (105111/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [14, 64, 36, 70, 12, 28, 20], ⟨456, true, (38133/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [15, 65, 37, 71, 41, 66, 40], ⟨468, true, (61299/500000)⟩⟩]
def state88 : List Endpoint := [⟨468, true, (61299/500000)⟩, ⟨456, true, (38133/125000)⟩, ⟨347, true, (105111/500000)⟩, ⟨135, false, (774507/1000000)⟩, ⟨378, true, (99417/500000)⟩, ⟨156, true, (117023/250000)⟩, ⟨167, true, (108161/500000)⟩, ⟨245, true, (32601/62500)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨468, true, (61299/500000)⟩, ⟨456, true, (38133/125000)⟩, ⟨347, true, (105111/500000)⟩, ⟨135, false, (774507/1000000)⟩, ⟨378, true, (99417/500000)⟩, ⟨156, true, (117023/250000)⟩, ⟨245, true, (32601/62500)⟩, ⟨237, true, (420863/1000000)⟩, ⟨123, true, (242863/500000)⟩, ⟨237, false, (463081/1000000)⟩, ⟨235, true, (353133/500000)⟩, ⟨125, true, (31947/100000)⟩, ⟨234, true, (157241/500000)⟩, ⟨17, true, (120137/500000)⟩, ⟨13, true, (31261/62500)⟩, ⟨57, false, (204417/1000000)⟩, ⟨35, true, (163107/200000)⟩, ⟨34, true, (39161/100000)⟩, ⟨46, true, (35063/200000)⟩, ⟨345, true, (225493/1000000)⟩, ⟨267, true, (20417/100000)⟩, ⟨357, true, (49227/250000)⟩, ⟨57, true, (143457/1000000)⟩, ⟨236, true, (98187/1000000)⟩, ⟨48, true, (196981/1000000)⟩, ⟨28, true, (1047/8000)⟩, ⟨367, true, (59253/500000)⟩, ⟨67, true, (64457/250000)⟩, ⟨37, false, (261133/500000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 23, 30, 33, 34, 37, 39, 42, 43, 49, 51, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 71, 72, 74] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [28, 26, 27, 40, 33, 15], ⟨56, false, (111587/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [29, 27, 28, 41, 18, 3], ⟨346, true, (126293/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [1, 36, 29, 24, 19, 21, 0], ⟨347, true, (216359/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [2, 37, 30, 25, 27, 39, 3], ⟨478, true, (58971/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,5, false⟩, [34, 25, 42, 11, 34], ⟨257, false, (67609/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,5, false⟩, [14, 31, 25, 28, 35, 0], ⟨256, false, (429307/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,4, false⟩, [15, 32, 26, 29, 18, 3], ⟨346, true, (7897/62500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, false⟩, [16, 33, 27, 30, 17, 28], ⟨356, true, (222489/1000000)⟩⟩]
def state89 : List Endpoint := [⟨356, true, (222489/1000000)⟩, ⟨346, true, (7897/62500)⟩, ⟨256, false, (429307/1000000)⟩, ⟨257, false, (67609/500000)⟩, ⟨478, true, (58971/500000)⟩, ⟨347, true, (216359/1000000)⟩, ⟨346, true, (126293/1000000)⟩, ⟨56, false, (111587/200000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 0,4, true⟩, [2, 42, 28, 46, 49, 40, 26], ⟨47, false, (31827/100000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,8, true⟩, [3, 43, 29, 47, 34, 40, 48], ⟨78, false, (1793/4000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,5, false⟩, [4, 44, 30, 48, 20, 2], ⟨357, true, (100597/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,1, false⟩, [5, 45, 31, 49, 19, 14, 48], ⟨137, false, (313579/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [6, 46, 32, 50, 18, 13], ⟨457, true, (89541/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [7, 47, 33, 51, 24, 18], ⟨157, true, (10663/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [43, 0, 49, 1, 31, 30, 28], ⟨37, true, (496247/1000000)⟩⟩, ⟨.polynomial 39, [55, 33, 8], ⟨34, true, (394667/1000000)⟩⟩]
def state90 : List Endpoint := [⟨34, true, (394667/1000000)⟩, ⟨37, true, (496247/1000000)⟩, ⟨157, true, (10663/62500)⟩, ⟨457, true, (89541/500000)⟩, ⟨137, false, (313579/1000000)⟩, ⟨357, true, (100597/500000)⟩, ⟨78, false, (1793/4000)⟩, ⟨47, false, (31827/100000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨34, true, (394667/1000000)⟩, ⟨37, true, (496247/1000000)⟩, ⟨137, false, (313579/1000000)⟩, ⟨357, true, (100597/500000)⟩, ⟨78, false, (1793/4000)⟩, ⟨47, false, (31827/100000)⟩, ⟨478, true, (58971/500000)⟩, ⟨378, true, (99417/500000)⟩, ⟨17, true, (120137/500000)⟩, ⟨345, true, (225493/1000000)⟩, ⟨35, false, (220/251)⟩, ⟨147, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 4, 5, 6, 7, 12, 20, 29, 35, 49, 51] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 123, [0, 3, 1, 9, 10], ⟨347, true, (218261/1000000)⟩⟩, ⟨.polynomial 73, [2, 12, 9, 0, 3], ⟨47, true, (314413/1000000)⟩⟩, ⟨.polynomial 73, [7, 4, 3, 13, 10], ⟨347, false, (44659/200000)⟩⟩, ⟨.polynomial 106, [4, 9, 1, 10, 0], ⟨78, true, (271041/500000)⟩⟩]
def state91 : List Endpoint := [⟨78, true, (271041/500000)⟩, ⟨347, false, (44659/200000)⟩, ⟨47, true, (314413/1000000)⟩, ⟨347, true, (218261/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFQ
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
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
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
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  exact false_of_endpoints (index := areaIndex (0,7,8))
    (l := 0) (u := 8) (low := (271041/500000)) (high := (1793/4000))
    hstate91 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsRmmmpp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAPR
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmppmm
