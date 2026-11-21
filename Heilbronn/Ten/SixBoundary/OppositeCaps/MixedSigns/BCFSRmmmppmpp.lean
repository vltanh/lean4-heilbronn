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

/-! The scalar contradiction of the BC/FS route Rmmmppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmppmpp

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (6,9,3) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨145, false, (141208199/251000000)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,8) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((321200918117/605000000000))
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
    cap_seed hs (2,5,1) true (10524993257/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10524993257/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1039544656743/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1039544656743/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,1,6,8⟩
def clause : Clause := [[(-1,[123, 268]), (-1,[236, 128]), (1,[238, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(-1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 8 0 3 1 6
def clause : Clause := [[(-1,[13, 268]), (-1,[136, 28]), (1,[16, 238]), (-1,[36, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 5 0 3 1 6
def clause : Clause := [[(1,[13, 456]), (-1,[136, 45]), (-1,[16, 345]), (-1,[36, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 8 0 3 1 6
def clause : Clause := [[(1,[13, 568]), (-1,[136, 58]), (-1,[16, 358]), (-1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (1,[235, 68]), (-1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (0,1,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (-1,[156, 23]), (1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [[(-1,[34, 268]), (-1,[348, 26]), (-1,[48, 236]), (1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 4 1 2 3 5 8
def clause : Clause := [[(-1,[235, 148]), (-1,[358, 124]), (1,[258, 134]), (-1,[238, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 5 7 0 2 3 4
def clause : Clause := [[(-1,[23, 457]), (-1,[234, 57]), (-1,[34, 257]), (1,[24, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (1,[56]), (1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.supportPent (6,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨0,2,3,5,6⟩
def clause : Clause := [[(-1,[23, 56]), (-1,[25, 36]), (1,[26, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 7 9 0 2 5 6
def clause : Clause := [[(-1,[25, 679]), (-1,[256, 79]), (1,[56, 279]), (-1,[26, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(-1,[36, 378]), (1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,3,6,8)
def clause : Clause := [[(-1,[236]), (-1,[268]), (1,[238]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.supportPent (0,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(-1,[26, 568]), (-1,[56, 268]), (1,[68, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,2,5,1)
def clause : Clause := [[(-1,[25]), (-1,[15]), (1,[12]), (1,[125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (-1,[256, 136]), (1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 7 5 1 6 9
def clause : Clause := [[(1,[156, 79]), (-1,[169, 57]), (-1,[569, 17]), (-1,[159, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 6 0 4 5 1
def clause : Clause := [[(-1,[45, 136]), (-1,[145, 36]), (-1,[15, 346]), (1,[14, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 6 0 5 1 8
def clause : Clause := [[(-1,[15, 368]), (-1,[158, 36]), (1,[18, 356]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.supportPent (7,4,8,6,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (-1,[36, 347]), (1,[37, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,2,3,5,8⟩
def clause : Clause := [[(-1,[236, 568]), (1,[256, 368]), (-1,[268, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,0,4,5,6⟩
def clause : Clause := [[(-1,[47, 567]), (-1,[57, 467]), (1,[67, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 0 3 4 5 1 7
def clause : Clause := [[(1,[145, 37]), (-1,[157, 34]), (-1,[147, 35]), (-1,[457, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(-1,[345, 268]), (-1,[458, 236]), (1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C68.terms (by
      have h := p.upper_area.2
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,4,8,6,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 52, 31], ⟨16, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [61, 49, 59, 52, 16], ⟨28, true, (29603/250000)⟩⟩, ⟨.polynomial 2, [56, 48, 55, 49, 14], ⟨15, true, (108087/1000000)⟩⟩, ⟨.polynomial 3, [48, 43, 46, 45, 10], ⟨128, true, (29883/125000)⟩⟩, ⟨.polynomial 4, [49, 41, 48, 0, 9], ⟨126, true, (22233/200000)⟩⟩, ⟨.polynomial 5, [59, 38, 56, 41, 21], ⟨358, true, (119151/1000000)⟩⟩, ⟨.polynomial 6, [61, 37, 58, 41, 20], ⟨346, true, (101499/1000000)⟩⟩, ⟨.polynomial 7, [61, 38, 59, 39, 21], ⟨356, true, (159429/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (159429/1000000)⟩, ⟨346, true, (101499/1000000)⟩, ⟨358, true, (119151/1000000)⟩, ⟨126, true, (22233/200000)⟩, ⟨128, true, (29883/125000)⟩, ⟨15, true, (108087/1000000)⟩, ⟨28, true, (29603/250000)⟩, ⟨16, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [43, 35, 41, 37, 11], ⟨148, true, (11843/100000)⟩⟩, ⟨.polynomial 9, [62, 38, 6, 44, 11], ⟨14, true, (571/4000)⟩⟩, ⟨.polynomial 10, [52, 35, 49, 36, 10], ⟨127, true, (31219/250000)⟩⟩, ⟨.polynomial 11, [62, 38, 59, 44, 12], ⟨48, true, (19549/200000)⟩⟩, ⟨.polynomial 12, [47, 61, 38, 66, 46, 9, 23], ⟨137, true, (167063/1000000)⟩⟩, ⟨.polynomial 13, [67, 50, 7, 69, 61, 57, 26], ⟨256, true, (35819/200000)⟩⟩, ⟨.polynomial 14, [67, 51, 45, 12, 66, 10, 19], ⟨16, true, (68287/500000)⟩⟩, ⟨.polynomial 15, [46, 65, 0, 51, 67, 44, 29], ⟨456, true, (52093/500000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (52093/500000)⟩, ⟨16, true, (68287/500000)⟩, ⟨256, true, (35819/200000)⟩, ⟨137, true, (167063/1000000)⟩, ⟨48, true, (19549/200000)⟩, ⟨127, true, (31219/250000)⟩, ⟨14, true, (571/4000)⟩, ⟨148, true, (11843/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [74, 42, 54, 6, 65, 58, 16], ⟨27, true, (147831/1000000)⟩⟩, ⟨.polynomial 17, [77, 1, 71, 58, 75, 10, 23], ⟨46, true, (13619/100000)⟩⟩, ⟨.polynomial 18, [49, 66, 3, 12, 70, 42, 32], ⟨568, true, (25821/250000)⟩⟩, ⟨.polynomial 19, [79, 0, 73, 56, 77, 49, 25], ⟨68, true, (132929/1000000)⟩⟩, ⟨.polynomial 20, [3, 69, 58], ⟨25, true, (333831/1000000)⟩⟩, ⟨.polynomial 21, [73, 3, 14], ⟨34, true, (330689/1000000)⟩⟩, ⟨.polynomial 22, [37, 74, 14], ⟨56, false, (312033/500000)⟩⟩, ⟨.polynomial 23, [75, 8, 54], ⟨13, true, (161287/500000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (161287/500000)⟩, ⟨56, false, (312033/500000)⟩, ⟨34, true, (330689/1000000)⟩, ⟨25, true, (333831/1000000)⟩, ⟨68, true, (132929/1000000)⟩, ⟨568, true, (25821/250000)⟩, ⟨46, true, (13619/100000)⟩, ⟨27, true, (147831/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [76, 4, 54], ⟨38, true, (318929/1000000)⟩⟩, ⟨.polynomial 25, [69, 66, 18], ⟨234, true, (287499/1000000)⟩⟩, ⟨.polynomial 26, [70, 12, 18], ⟨235, true, (107881/250000)⟩⟩, ⟨.polynomial 27, [71, 22, 58], ⟨123, true, (59433/200000)⟩⟩, ⟨.polynomial 28, [66, 17, 53], ⟨125, true, (77719/250000)⟩⟩, ⟨.polynomial 29, [83, 42], ⟨58, true, (154631/500000)⟩⟩, ⟨.polynomial 30, [6, 43], ⟨18, true, (71873/500000)⟩⟩, ⟨.polynomial 31, [53, 8], ⟨59, true, (68/625)⟩⟩]
def state3 : List Endpoint := [⟨59, true, (68/625)⟩, ⟨18, true, (71873/500000)⟩, ⟨58, true, (154631/500000)⟩, ⟨125, true, (77719/250000)⟩, ⟨123, true, (59433/200000)⟩, ⟨235, true, (107881/250000)⟩, ⟨234, true, (287499/1000000)⟩, ⟨38, true, (318929/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [61], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 33, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 34, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 35, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [53, 74, 85, 19, 90, 9], ⟨357, true, (151701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [51, 68, 22, 89, 3, 1], ⟨26, false, (106957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [52, 69, 23, 90, 53, 35], ⟨56, false, (76781/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [53, 70, 24, 91, 17, 74], ⟨346, true, (54117/500000)⟩⟩]
def state4 : List Endpoint := [⟨346, true, (54117/500000)⟩, ⟨56, false, (76781/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨357, true, (151701/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [54, 71, 25, 92, 49, 42], ⟨156, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [55, 72, 26, 93, 11, 35, 65], ⟨568, true, (10529/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [47, 72, 79, 86, 101, 20, 30], ⟨46, true, (10077/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [48, 73, 80, 87, 22, 97, 13], ⟨56, true, (39709/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,1, true⟩, [49, 74, 81, 88, 101, 20, 13], ⟨16, true, (3063/20000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 2,1, true⟩, [50, 75, 82, 89, 17, 41], ⟨126, true, (115063/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [51, 76, 83, 90, 17, 78, 70], ⟨156, true, (319833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [52, 77, 84, 91, 85, 10, 68], ⟨567, true, (26399/250000)⟩⟩]
def state5 : List Endpoint := [⟨567, true, (26399/250000)⟩, ⟨156, true, (319833/1000000)⟩, ⟨126, true, (115063/1000000)⟩, ⟨16, true, (3063/20000)⟩, ⟨56, true, (39709/100000)⟩, ⟨46, true, (10077/62500)⟩, ⟨568, true, (10529/62500)⟩, ⟨156, false, (722479/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨567, true, (26399/250000)⟩, ⟨156, true, (319833/1000000)⟩, ⟨126, true, (115063/1000000)⟩, ⟨16, true, (3063/20000)⟩, ⟨56, true, (39709/100000)⟩, ⟨46, true, (10077/62500)⟩, ⟨568, true, (10529/62500)⟩, ⟨156, false, (722479/1000000)⟩, ⟨346, true, (54117/500000)⟩, ⟨56, false, (76781/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (68/625)⟩, ⟨125, true, (77719/250000)⟩, ⟨123, true, (59433/200000)⟩, ⟨235, true, (107881/250000)⟩, ⟨234, true, (287499/1000000)⟩, ⟨38, true, (318929/1000000)⟩, ⟨13, true, (161287/500000)⟩, ⟨34, true, (330689/1000000)⟩, ⟨25, true, (333831/1000000)⟩, ⟨256, true, (35819/200000)⟩, ⟨137, true, (167063/1000000)⟩, ⟨127, true, (31219/250000)⟩, ⟨148, true, (11843/100000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨16, false, (47399/100000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 26, 27, 34, 35, 37, 39, 40, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 89, 90, 91, 92, 94, 97, 100, 102, 104, 108] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [33, 50, 26, 61, 19, 59, 58], ⟨347, true, (88357/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [31, 51, 52, 54, 23, 70, 22], ⟨37, true, (77063/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [32, 52, 53, 55, 7, 6, 5], ⟨67, true, (194811/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [33, 53, 54, 56, 22, 21, 20], ⟨237, true, (62581/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [34, 54, 55, 57, 67, 20], ⟨127, true, (64751/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [35, 55, 56, 58, 13, 33, 61], ⟨367, true, (106499/1000000)⟩⟩, ⟨.polynomial 36, [75, 47], ⟨58, true, (389011/1000000)⟩⟩, ⟨.polynomial 37, [75, 12, 15], ⟨34, true, (181233/500000)⟩⟩]
def state6 : List Endpoint := [⟨34, true, (181233/500000)⟩, ⟨58, true, (389011/1000000)⟩, ⟨367, true, (106499/1000000)⟩, ⟨127, true, (64751/500000)⟩, ⟨237, true, (62581/200000)⟩, ⟨67, true, (194811/1000000)⟩, ⟨37, true, (77063/200000)⟩, ⟨347, true, (88357/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [51, 76, 12], ⟨356, false, (77281/200000)⟩⟩, ⟨.polynomial 39, [52, 7, 76], ⟨357, false, (19909/50000)⟩⟩, ⟨.polynomial 0, [78, 13, 66], ⟨13, true, (6783/20000)⟩⟩, ⟨.polynomial 40, [79, 8, 5], ⟨37, true, (39431/100000)⟩⟩, ⟨.polynomial 41, [77, 74, 20], ⟨234, true, (147117/500000)⟩⟩, ⟨.polynomial 42, [78, 15, 69], ⟨123, true, (301063/1000000)⟩⟩, ⟨.polynomial 43, [75, 9, 64], ⟨125, true, (157751/500000)⟩⟩, ⟨.polynomial 44, [15, 62, 60], ⟨569, true, (72899/250000)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (72899/250000)⟩, ⟨125, true, (157751/500000)⟩, ⟨123, true, (301063/1000000)⟩, ⟨234, true, (147117/500000)⟩, ⟨37, true, (39431/100000)⟩, ⟨13, true, (6783/20000)⟩, ⟨357, false, (19909/50000)⟩, ⟨356, false, (77281/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 2, [85, 82, 5, 31, 56], ⟨15, true, (12117/100000)⟩⟩, ⟨.polynomial 5, [86, 74, 37, 76, 61], ⟨358, true, (62543/500000)⟩⟩, ⟨.polynomial 6, [10, 74, 86, 76, 60], ⟨346, true, (14089/125000)⟩⟩, ⟨.polynomial 45, [87, 20, 23, 75, 10], ⟨16, true, (172549/1000000)⟩⟩, ⟨.polynomial 46, [8, 81, 87, 16, 10], ⟨27, true, (165179/1000000)⟩⟩, ⟨.polynomial 11, [41, 73, 14, 78, 52], ⟨48, true, (12401/100000)⟩⟩, ⟨.polynomial 47, [7, 90, 23, 93, 46, 11, 65], ⟨126, true, (13671/100000)⟩⟩, ⟨.polynomial 48, [9, 90, 48, 46, 19, 6, 66], ⟨127, true, (13883/100000)⟩⟩]
def state8 : List Endpoint := [⟨127, true, (13883/100000)⟩, ⟨126, true, (13671/100000)⟩, ⟨48, true, (12401/100000)⟩, ⟨27, true, (165179/1000000)⟩, ⟨16, true, (172549/1000000)⟩, ⟨346, true, (14089/125000)⟩, ⟨358, true, (62543/500000)⟩, ⟨15, true, (12117/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 12, [82, 91, 75, 93, 23, 7, 63], ⟨137, true, (183527/1000000)⟩⟩, ⟨.polynomial 49, [17, 85, 82, 95, 3, 90, 66], ⟨246, true, (5939/62500)⟩⟩, ⟨.polynomial 13, [95, 86, 8, 96, 19, 91, 67], ⟨256, true, (49527/250000)⟩⟩, ⟨.polynomial 50, [45, 54, 9, 90, 91, 81, 41], ⟨258, true, (260821/1000000)⟩⟩, ⟨.polynomial 51, [97, 79, 11, 27, 17, 81, 60], ⟨47, true, (134051/1000000)⟩⟩, ⟨.polynomial 52, [100, 82, 16, 96, 21, 90, 19], ⟨24, true, (175101/1000000)⟩⟩, ⟨.polynomial 19, [101, 36, 99, 90, 53, 85, 65], ⟨68, true, (147751/1000000)⟩⟩, ⟨.polynomial 53, [41, 40, 4], ⟨25, false, (315027/500000)⟩⟩]
def state9 : List Endpoint := [⟨25, false, (315027/500000)⟩, ⟨68, true, (147751/1000000)⟩, ⟨24, true, (175101/1000000)⟩, ⟨47, true, (134051/1000000)⟩, ⟨258, true, (260821/1000000)⟩, ⟨256, true, (49527/250000)⟩, ⟨246, true, (5939/62500)⟩, ⟨137, true, (183527/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨25, false, (315027/500000)⟩, ⟨68, true, (147751/1000000)⟩, ⟨24, true, (175101/1000000)⟩, ⟨47, true, (134051/1000000)⟩, ⟨258, true, (260821/1000000)⟩, ⟨256, true, (49527/250000)⟩, ⟨246, true, (5939/62500)⟩, ⟨137, true, (183527/1000000)⟩, ⟨127, true, (13883/100000)⟩, ⟨126, true, (13671/100000)⟩, ⟨48, true, (12401/100000)⟩, ⟨27, true, (165179/1000000)⟩, ⟨16, true, (172549/1000000)⟩, ⟨346, true, (14089/125000)⟩, ⟨358, true, (62543/500000)⟩, ⟨15, true, (12117/100000)⟩, ⟨569, true, (72899/250000)⟩, ⟨37, true, (39431/100000)⟩, ⟨58, true, (389011/1000000)⟩, ⟨56, true, (39709/100000)⟩, ⟨46, true, (10077/62500)⟩, ⟨156, false, (722479/1000000)⟩, ⟨56, false, (76781/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨356, true, (159429/1000000)⟩, ⟨16, false, (47399/100000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 25, 36, 37, 39, 41, 42, 43, 44, 45, 46, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 20, [11, 66, 61], ⟨25, true, (351179/1000000)⟩⟩, ⟨.polynomial 21, [68, 21, 14], ⟨34, true, (11467/31250)⟩⟩, ⟨.polynomial 23, [69, 14, 58], ⟨13, true, (358549/1000000)⟩⟩, ⟨.polynomial 24, [70, 4, 58], ⟨38, true, (333751/1000000)⟩⟩, ⟨.polynomial 25, [68, 10, 17], ⟨234, true, (4699/15625)⟩⟩, ⟨.polynomial 26, [69, 10, 33], ⟨235, true, (450537/1000000)⟩⟩, ⟨.polynomial 27, [70, 15, 62], ⟨123, true, (32271/100000)⟩⟩, ⟨.polynomial 28, [68, 15, 57], ⟨125, true, (32483/100000)⟩⟩]
def state10 : List Endpoint := [⟨125, true, (32483/100000)⟩, ⟨123, true, (32271/100000)⟩, ⟨235, true, (450537/1000000)⟩, ⟨234, true, (4699/15625)⟩, ⟨38, true, (333751/1000000)⟩, ⟨13, true, (358549/1000000)⟩, ⟨34, true, (11467/31250)⟩, ⟨25, true, (351179/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [33], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 31, [25, 31], ⟨59, true, (11651/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [10, 71, 76, 21, 8, 5, 69], ⟨347, true, (185599/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [11, 72, 77, 22, 79, 5], ⟨357, true, (8447/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [12, 73, 78, 23, 30, 16], ⟨578, true, (95919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [56, 41, 32, 80, 10, 28], ⟨16, true, (35059/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [57, 2, 80, 31, 84, 13], ⟨27, true, (167853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [57, 71, 1, 82, 58, 30], ⟨56, false, (153101/250000)⟩⟩]
def state11 : List Endpoint := [⟨56, false, (153101/250000)⟩, ⟨27, true, (167853/1000000)⟩, ⟨16, true, (35059/200000)⟩, ⟨578, true, (95919/1000000)⟩, ⟨357, true, (8447/50000)⟩, ⟨347, true, (185599/1000000)⟩, ⟨59, true, (11651/100000)⟩, ⟨149, true, (1/5)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [58, 72, 2, 83, 14, 74], ⟨346, true, (113343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [59, 73, 3, 84, 35, 31, 66], ⟨568, true, (45991/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [57, 71, 84, 21, 83, 9, 66], ⟨179, true, (107421/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [53, 74, 79, 83, 21, 17, 29], ⟨46, true, (187101/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [54, 75, 80, 84, 19, 88, 38], ⟨56, true, (432859/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [55, 76, 81, 85, 82, 9, 8], ⟨567, true, (109921/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [56, 77, 82, 86, 30, 29, 68], ⟨167, true, (122259/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 73, 74, 76, 21, 91, 20], ⟨37, true, (415389/1000000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (415389/1000000)⟩, ⟨167, true, (122259/1000000)⟩, ⟨567, true, (109921/1000000)⟩, ⟨56, true, (432859/1000000)⟩, ⟨46, true, (187101/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨568, true, (45991/250000)⟩, ⟨346, true, (113343/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 74, 75, 77, 4, 3, 10], ⟨67, true, (13739/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [55, 75, 76, 78, 20, 19, 18], ⟨237, true, (329131/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [56, 76, 77, 79, 9, 54, 82], ⟨367, true, (6709/62500)⟩⟩, ⟨.polynomial 55, [12, 93, 88], ⟨25, true, (353853/1000000)⟩⟩, ⟨.polynomial 37, [95, 8, 11], ⟨34, true, (98361/250000)⟩⟩, ⟨.polynomial 38, [72, 96, 8], ⟨356, false, (87659/250000)⟩⟩, ⟨.polynomial 39, [73, 6, 96], ⟨357, false, (184053/500000)⟩⟩, ⟨.polynomial 0, [98, 17, 87], ⟨13, true, (72259/200000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (72259/200000)⟩, ⟨357, false, (184053/500000)⟩, ⟨356, false, (87659/250000)⟩, ⟨34, true, (98361/250000)⟩, ⟨25, true, (353853/1000000)⟩, ⟨367, true, (6709/62500)⟩, ⟨237, true, (329131/1000000)⟩, ⟨67, true, (13739/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [99, 7, 5], ⟨37, true, (52521/125000)⟩⟩, ⟨.polynomial 41, [97, 39, 16], ⟨234, true, (301367/1000000)⟩⟩, ⟨.polynomial 56, [22, 41, 84], ⟨135, true, (445467/1000000)⟩⟩, ⟨.polynomial 57, [85, 13, 12], ⟨156, true, (16259/50000)⟩⟩, ⟨.polynomial 44, [14, 83, 81], ⟨569, true, (295921/1000000)⟩⟩, ⟨.polynomial 2, [105, 102, 5, 27, 77], ⟨15, true, (1019/8000)⟩⟩, ⟨.polynomial 5, [106, 95, 34, 97, 82], ⟨358, true, (12729/100000)⟩⟩, ⟨.polynomial 6, [10, 95, 106, 97, 81], ⟨346, true, (117077/1000000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (117077/1000000)⟩, ⟨358, true, (12729/100000)⟩, ⟨15, true, (1019/8000)⟩, ⟨569, true, (295921/1000000)⟩, ⟨156, true, (16259/50000)⟩, ⟨135, true, (445467/1000000)⟩, ⟨234, true, (301367/1000000)⟩, ⟨37, true, (52521/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨346, true, (117077/1000000)⟩, ⟨358, true, (12729/100000)⟩, ⟨15, true, (1019/8000)⟩, ⟨569, true, (295921/1000000)⟩, ⟨156, true, (16259/50000)⟩, ⟨135, true, (445467/1000000)⟩, ⟨234, true, (301367/1000000)⟩, ⟨37, true, (52521/125000)⟩, ⟨13, true, (72259/200000)⟩, ⟨357, false, (184053/500000)⟩, ⟨356, false, (87659/250000)⟩, ⟨34, true, (98361/250000)⟩, ⟨25, true, (353853/1000000)⟩, ⟨367, true, (6709/62500)⟩, ⟨237, true, (329131/1000000)⟩, ⟨67, true, (13739/62500)⟩, ⟨567, true, (109921/1000000)⟩, ⟨56, true, (432859/1000000)⟩, ⟨46, true, (187101/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨568, true, (45991/250000)⟩, ⟨56, false, (153101/250000)⟩, ⟨357, true, (8447/50000)⟩, ⟨347, true, (185599/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨125, true, (32483/100000)⟩, ⟨123, true, (32271/100000)⟩, ⟨38, true, (333751/1000000)⟩, ⟨256, true, (49527/250000)⟩, ⟨137, true, (183527/1000000)⟩, ⟨58, true, (389011/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 24, 28, 29, 31, 32, 33, 36, 45, 47, 58, 61, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [74, 62, 73, 5, 49], ⟨356, true, (160563/1000000)⟩⟩, ⟨.polynomial 58, [73, 21, 31, 17, 22], ⟨578, true, (611/6250)⟩⟩, ⟨.polynomial 45, [75, 6, 19, 64, 12], ⟨16, true, (6283/31250)⟩⟩, ⟨.polynomial 46, [10, 70, 75, 17, 12], ⟨27, true, (94653/500000)⟩⟩, ⟨.polynomial 11, [31, 62, 34, 67, 42], ⟨48, true, (63303/500000)⟩⟩, ⟨.polynomial 47, [30, 78, 9, 81, 33, 13, 55], ⟨126, true, (15063/100000)⟩⟩, ⟨.polynomial 48, [32, 78, 35, 18, 20, 8, 56], ⟨127, true, (156163/1000000)⟩⟩, ⟨.polynomial 12, [71, 79, 64, 81, 30, 9, 53], ⟨137, true, (186757/1000000)⟩⟩]
def state15 : List Endpoint := [⟨137, true, (186757/1000000)⟩, ⟨127, true, (156163/1000000)⟩, ⟨126, true, (15063/100000)⟩, ⟨48, true, (63303/500000)⟩, ⟨27, true, (94653/500000)⟩, ⟨16, true, (6283/31250)⟩, ⟨578, true, (611/6250)⟩, ⟨356, true, (160563/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 49, [19, 74, 71, 83, 3, 78, 56], ⟨246, true, (10053/100000)⟩⟩, ⟨.polynomial 13, [83, 75, 10, 84, 39, 79, 57], ⟨256, true, (19847/100000)⟩⟩, ⟨.polynomial 51, [84, 67, 12, 33, 18, 69, 49], ⟨47, true, (138943/1000000)⟩⟩, ⟨.polynomial 52, [87, 70, 17, 83, 22, 78, 20], ⟨24, true, (49759/250000)⟩⟩, ⟨.polynomial 19, [88, 32, 86, 78, 24, 73, 54], ⟨68, true, (152139/1000000)⟩⟩, ⟨.polynomial 53, [45, 34, 3], ⟨25, false, (78481/125000)⟩⟩, ⟨.polynomial 20, [10, 86, 81], ⟨25, true, (187653/500000)⟩⟩, ⟨.polynomial 21, [88, 33, 15], ⟨34, true, (198589/500000)⟩⟩]
def state16 : List Endpoint := [⟨34, true, (198589/500000)⟩, ⟨25, true, (187653/500000)⟩, ⟨25, false, (78481/125000)⟩, ⟨68, true, (152139/1000000)⟩, ⟨24, true, (49759/250000)⟩, ⟨47, true, (138943/1000000)⟩, ⟨256, true, (19847/100000)⟩, ⟨246, true, (10053/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 23, [89, 13, 78], ⟨13, true, (24191/62500)⟩⟩, ⟨.polynomial 24, [90, 4, 78], ⟨38, true, (338139/1000000)⟩⟩, ⟨.polynomial 25, [88, 9, 18], ⟨234, true, (310607/1000000)⟩⟩, ⟨.polynomial 26, [89, 9, 18], ⟨235, true, (452033/1000000)⟩⟩, ⟨.polynomial 27, [90, 14, 82], ⟨123, true, (33663/100000)⟩⟩, ⟨.polynomial 28, [88, 14, 77], ⟨125, true, (342163/1000000)⟩⟩, ⟨.polynomial 59, [44, 14, 78], ⟨135, true, (448697/1000000)⟩⟩, ⟨.polynomial 60, [79, 21, 76], ⟨158, true, (3547/12500)⟩⟩]
def state17 : List Endpoint := [⟨158, true, (3547/12500)⟩, ⟨135, true, (448697/1000000)⟩, ⟨125, true, (342163/1000000)⟩, ⟨123, true, (33663/100000)⟩, ⟨235, true, (452033/1000000)⟩, ⟨234, true, (310607/1000000)⟩, ⟨38, true, (338139/1000000)⟩, ⟨13, true, (24191/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 31, [27, 45], ⟨59, true, (29693/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [11, 92, 97, 21, 101, 75], ⟨37, false, (301529/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [12, 93, 98, 22, 10, 7, 91], ⟨347, true, (191757/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [13, 94, 99, 23, 101, 7], ⟨357, true, (42439/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [78, 27, 45, 101, 11, 30], ⟨16, true, (204663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [79, 1, 101, 36, 105, 14], ⟨27, true, (189779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [79, 92, 1, 103, 80, 32], ⟨56, false, (61153/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [80, 93, 2, 104, 15, 95], ⟨346, true, (117603/1000000)⟩⟩]
def state18 : List Endpoint := [⟨346, true, (117603/1000000)⟩, ⟨56, false, (61153/100000)⟩, ⟨27, true, (189779/1000000)⟩, ⟨16, true, (204663/1000000)⟩, ⟨357, true, (42439/250000)⟩, ⟨347, true, (191757/1000000)⟩, ⟨37, false, (301529/500000)⟩, ⟨59, true, (29693/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [81, 94, 3, 105, 106, 9], ⟨356, true, (80509/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [82, 95, 4, 106, 63, 34, 9], ⟨568, true, (186217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, false⟩, [8, 47, 49, 107, 85, 23], ⟨46, false, (533421/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [4, 51, 50, 107, 65, 1], ⟨578, true, (98243/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [77, 97, 102, 106, 24, 20, 31], ⟨46, true, (200207/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [78, 98, 103, 107, 22, 111, 67], ⟨56, true, (446631/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [79, 99, 104, 108, 16, 15, 14], ⟨156, true, (82921/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [80, 100, 105, 109, 106, 11, 3], ⟨567, true, (22119/200000)⟩⟩]
def state19 : List Endpoint := [⟨567, true, (22119/200000)⟩, ⟨156, true, (82921/250000)⟩, ⟨56, true, (446631/1000000)⟩, ⟨46, true, (200207/1000000)⟩, ⟨578, true, (98243/1000000)⟩, ⟨46, false, (533421/1000000)⟩, ⟨568, true, (186217/1000000)⟩, ⟨356, true, (80509/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨567, true, (22119/200000)⟩, ⟨156, true, (82921/250000)⟩, ⟨56, true, (446631/1000000)⟩, ⟨46, true, (200207/1000000)⟩, ⟨46, false, (533421/1000000)⟩, ⟨568, true, (186217/1000000)⟩, ⟨356, true, (80509/500000)⟩, ⟨346, true, (117603/1000000)⟩, ⟨56, false, (61153/100000)⟩, ⟨27, true, (189779/1000000)⟩, ⟨16, true, (204663/1000000)⟩, ⟨357, true, (42439/250000)⟩, ⟨347, true, (191757/1000000)⟩, ⟨59, true, (29693/250000)⟩, ⟨125, true, (342163/1000000)⟩, ⟨123, true, (33663/100000)⟩, ⟨235, true, (452033/1000000)⟩, ⟨234, true, (310607/1000000)⟩, ⟨38, true, (338139/1000000)⟩, ⟨13, true, (24191/62500)⟩, ⟨34, true, (198589/500000)⟩, ⟨25, false, (78481/125000)⟩, ⟨68, true, (152139/1000000)⟩, ⟨256, true, (19847/100000)⟩, ⟨246, true, (10053/100000)⟩, ⟨137, true, (186757/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨58, true, (389011/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 22, 23, 24, 26, 27, 30, 31, 32, 59, 64, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [35, 54, 55, 57, 20, 72, 19], ⟨37, true, (439469/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 55, 56, 58, 4, 3, 11], ⟨67, true, (241679/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [37, 56, 57, 59, 19, 18, 17], ⟨237, true, (338287/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [38, 57, 58, 60, 10, 9, 63], ⟨367, true, (108311/1000000)⟩⟩, ⟨.polynomial 55, [13, 74, 69], ⟨25, true, (375779/1000000)⟩⟩, ⟨.polynomial 37, [76, 8, 12], ⟨34, true, (41081/100000)⟩⟩, ⟨.polynomial 38, [54, 77, 8], ⟨356, false, (10527/31250)⟩⟩, ⟨.polynomial 39, [6, 77, 18], ⟨35, true, (28089/40000)⟩⟩]
def state20 : List Endpoint := [⟨35, true, (28089/40000)⟩, ⟨356, false, (10527/31250)⟩, ⟨34, true, (41081/100000)⟩, ⟨25, true, (375779/1000000)⟩, ⟨367, true, (108311/1000000)⟩, ⟨237, true, (338287/1000000)⟩, ⟨67, true, (241679/1000000)⟩, ⟨37, true, (439469/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 39, [56, 7, 78], ⟨357, false, (172013/500000)⟩⟩, ⟨.polynomial 0, [80, 19, 69], ⟨13, true, (390663/1000000)⟩⟩, ⟨.polynomial 40, [81, 8, 6], ⟨37, true, (44299/100000)⟩⟩, ⟨.polynomial 41, [79, 35, 18], ⟨234, true, (311133/1000000)⟩⟩, ⟨.polynomial 61, [80, 35, 18], ⟨235, true, (56561/125000)⟩⟩, ⟨.polynomial 56, [24, 38, 67], ⟨135, true, (449513/1000000)⟩⟩, ⟨.polynomial 44, [14, 66, 64], ⟨569, true, (59319/200000)⟩⟩, ⟨.polynomial 2, [7, 84, 5, 28, 60], ⟨15, true, (16679/125000)⟩⟩]
def state21 : List Endpoint := [⟨15, true, (16679/125000)⟩, ⟨569, true, (59319/200000)⟩, ⟨135, true, (449513/1000000)⟩, ⟨235, true, (56561/125000)⟩, ⟨234, true, (311133/1000000)⟩, ⟨37, true, (44299/100000)⟩, ⟨13, true, (390663/1000000)⟩, ⟨357, false, (172013/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 6, [10, 76, 87, 78, 63], ⟨346, true, (29881/250000)⟩⟩, ⟨.polynomial 7, [9, 77, 88, 3, 64], ⟨356, true, (40573/250000)⟩⟩, ⟨.polynomial 62, [10, 83, 88, 5, 39], ⟨357, true, (171041/1000000)⟩⟩, ⟨.polynomial 58, [89, 24, 47, 19, 27], ⟨578, true, (98671/1000000)⟩⟩, ⟨.polynomial 45, [91, 21, 22, 80, 13], ⟨16, true, (214873/1000000)⟩⟩, ⟨.polynomial 46, [10, 86, 91, 18, 12], ⟨27, true, (211201/1000000)⟩⟩, ⟨.polynomial 11, [40, 78, 50, 83, 58], ⟨48, true, (1019/8000)⟩⟩, ⟨.polynomial 47, [37, 94, 24, 97, 46, 13, 71], ⟨126, true, (79979/500000)⟩⟩]
def state22 : List Endpoint := [⟨126, true, (79979/500000)⟩, ⟨48, true, (1019/8000)⟩, ⟨27, true, (211201/1000000)⟩, ⟨16, true, (214873/1000000)⟩, ⟨578, true, (98671/1000000)⟩, ⟨357, true, (171041/1000000)⟩, ⟨356, true, (40573/250000)⟩, ⟨346, true, (29881/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 48, [39, 94, 49, 19, 21, 8, 72], ⟨127, true, (41821/250000)⟩⟩, ⟨.polynomial 12, [87, 95, 80, 17, 37, 9, 69], ⟨137, true, (38137/200000)⟩⟩, ⟨.polynomial 63, [89, 48, 82, 97, 87, 28, 30], ⟨358, true, (32327/250000)⟩⟩, ⟨.polynomial 49, [21, 91, 88, 100, 4, 95, 73], ⟨246, true, (6469/62500)⟩⟩, ⟨.polynomial 13, [20, 92, 1, 101, 56, 96, 74], ⟨256, true, (4003/20000)⟩⟩, ⟨.polynomial 51, [21, 84, 13, 41, 19, 86, 66], ⟨47, true, (2268/15625)⟩⟩, ⟨.polynomial 52, [104, 87, 18, 100, 24, 95, 21], ⟨24, true, (110151/500000)⟩⟩, ⟨.polynomial 19, [105, 36, 23, 95, 26, 90, 71], ⟨68, true, (156141/1000000)⟩⟩]
def state23 : List Endpoint := [⟨68, true, (156141/1000000)⟩, ⟨24, true, (110151/500000)⟩, ⟨47, true, (2268/15625)⟩, ⟨256, true, (4003/20000)⟩, ⟨246, true, (6469/62500)⟩, ⟨358, true, (32327/250000)⟩, ⟨137, true, (38137/200000)⟩, ⟨127, true, (41821/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨68, true, (156141/1000000)⟩, ⟨24, true, (110151/500000)⟩, ⟨47, true, (2268/15625)⟩, ⟨256, true, (4003/20000)⟩, ⟨246, true, (6469/62500)⟩, ⟨358, true, (32327/250000)⟩, ⟨137, true, (38137/200000)⟩, ⟨127, true, (41821/250000)⟩, ⟨126, true, (79979/500000)⟩, ⟨48, true, (1019/8000)⟩, ⟨27, true, (211201/1000000)⟩, ⟨16, true, (214873/1000000)⟩, ⟨578, true, (98671/1000000)⟩, ⟨357, true, (171041/1000000)⟩, ⟨356, true, (40573/250000)⟩, ⟨346, true, (29881/250000)⟩, ⟨15, true, (16679/125000)⟩, ⟨569, true, (59319/200000)⟩, ⟨37, true, (44299/100000)⟩, ⟨25, true, (375779/1000000)⟩, ⟨367, true, (108311/1000000)⟩, ⟨67, true, (241679/1000000)⟩, ⟨567, true, (22119/200000)⟩, ⟨56, true, (446631/1000000)⟩, ⟨46, true, (200207/1000000)⟩, ⟨56, false, (61153/100000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨58, true, (389011/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 27, 28, 30, 32, 34, 35, 40, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 64, [32, 19, 47], ⟨235, false, (187429/250000)⟩⟩, ⟨.polynomial 53, [31, 26, 4], ⟨25, false, (312647/500000)⟩⟩, ⟨.polynomial 20, [12, 71, 66], ⟨25, true, (397201/1000000)⟩⟩, ⟨.polynomial 21, [73, 27, 18], ⟨34, true, (412731/1000000)⟩⟩, ⟨.polynomial 65, [22, 73, 17], ⟨35, true, (707031/1000000)⟩⟩, ⟨.polynomial 23, [75, 16, 64], ⟨13, true, (400873/1000000)⟩⟩, ⟨.polynomial 24, [76, 6, 64], ⟨38, true, (342141/1000000)⟩⟩, ⟨.polynomial 66, [9, 76, 63], ⟨45, true, (20697/62500)⟩⟩]
def state24 : List Endpoint := [⟨45, true, (20697/62500)⟩, ⟨38, true, (342141/1000000)⟩, ⟨13, true, (400873/1000000)⟩, ⟨35, true, (707031/1000000)⟩, ⟨34, true, (412731/1000000)⟩, ⟨25, true, (397201/1000000)⟩, ⟨25, false, (312647/500000)⟩, ⟨235, false, (187429/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 25, [75, 12, 23], ⟨234, true, (79007/250000)⟩⟩, ⟨.polynomial 26, [76, 12, 23], ⟨235, true, (227721/500000)⟩⟩, ⟨.polynomial 27, [77, 18, 69], ⟨123, true, (172979/500000)⟩⟩, ⟨.polynomial 28, [75, 18, 64], ⟨125, true, (88321/250000)⟩⟩, ⟨.polynomial 59, [25, 18, 65], ⟨135, true, (227363/500000)⟩⟩, ⟨.polynomial 60, [66, 25, 63], ⟨158, true, (284671/1000000)⟩⟩, ⟨.polynomial 67, [32, 59], ⟨78, true, (98703/500000)⟩⟩, ⟨.polynomial 31, [32, 40], ⟨59, true, (1864/15625)⟩⟩]
def state25 : List Endpoint := [⟨59, true, (1864/15625)⟩, ⟨78, true, (98703/500000)⟩, ⟨158, true, (284671/1000000)⟩, ⟨135, true, (227363/500000)⟩, ⟨125, true, (88321/250000)⟩, ⟨123, true, (172979/500000)⟩, ⟨235, true, (227721/500000)⟩, ⟨234, true, (79007/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 68, [3], ⟨345, false, (272637/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [15, 81, 86, 27, 89, 64], ⟨37, false, (601941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [16, 82, 87, 28, 14, 9, 80], ⟨347, true, (48789/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [17, 83, 88, 29, 14, 9], ⟨357, true, (86447/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [67, 34, 43, 90, 14, 36], ⟨16, true, (54607/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [67, 80, 0, 91, 68, 37], ⟨56, false, (610677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [68, 81, 1, 92, 18, 83], ⟨346, true, (23959/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [69, 82, 2, 93, 18, 10], ⟨356, true, (20463/125000)⟩⟩]
def state26 : List Endpoint := [⟨356, true, (20463/125000)⟩, ⟨346, true, (23959/200000)⟩, ⟨56, false, (610677/1000000)⟩, ⟨16, true, (54607/250000)⟩, ⟨357, true, (86447/500000)⟩, ⟨347, true, (48789/250000)⟩, ⟨37, false, (601941/1000000)⟩, ⟨345, false, (272637/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 83, 3, 94, 52, 29, 10], ⟨568, true, (37559/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, false⟩, [7, 45, 46, 95, 73, 27], ⟨46, false, (21223/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [4, 48, 47, 95, 54, 1], ⟨578, true, (1981/20000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [66, 85, 90, 94, 28, 23, 36], ⟨46, true, (104273/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [67, 86, 91, 95, 25, 23, 56], ⟨56, true, (7172/15625)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [68, 87, 92, 96, 39, 47, 14], ⟨67, true, (253063/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [69, 88, 93, 97, 18, 17, 16], ⟨156, true, (83971/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [70, 89, 94, 98, 95, 11, 4], ⟨567, true, (111441/1000000)⟩⟩]
def state27 : List Endpoint := [⟨567, true, (111441/1000000)⟩, ⟨156, true, (83971/250000)⟩, ⟨67, true, (253063/1000000)⟩, ⟨56, true, (7172/15625)⟩, ⟨46, true, (104273/500000)⟩, ⟨578, true, (1981/20000)⟩, ⟨46, false, (21223/40000)⟩, ⟨568, true, (37559/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [67, 85, 86, 88, 28, 27, 26], ⟨37, true, (453443/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [68, 86, 87, 89, 24, 23, 22], ⟨237, true, (172011/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [69, 87, 88, 90, 11, 10, 93], ⟨367, true, (109117/1000000)⟩⟩, ⟨.polynomial 36, [30, 80], ⟨58, true, (79263/200000)⟩⟩, ⟨.polynomial 37, [106, 8, 13], ⟨34, true, (421341/1000000)⟩⟩, ⟨.polynomial 38, [84, 107, 8], ⟨356, false, (324487/1000000)⟩⟩, ⟨.polynomial 39, [5, 107, 18], ⟨35, true, (719337/1000000)⟩⟩, ⟨.polynomial 39, [86, 6, 108], ⟨357, false, (82513/250000)⟩⟩]
def state28 : List Endpoint := [⟨357, false, (82513/250000)⟩, ⟨35, true, (719337/1000000)⟩, ⟨356, false, (324487/1000000)⟩, ⟨34, true, (421341/1000000)⟩, ⟨58, true, (79263/200000)⟩, ⟨367, true, (109117/1000000)⟩, ⟨237, true, (172011/500000)⟩, ⟨37, true, (453443/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨357, false, (82513/250000)⟩, ⟨35, true, (719337/1000000)⟩, ⟨356, false, (324487/1000000)⟩, ⟨34, true, (421341/1000000)⟩, ⟨58, true, (79263/200000)⟩, ⟨367, true, (109117/1000000)⟩, ⟨237, true, (172011/500000)⟩, ⟨567, true, (111441/1000000)⟩, ⟨156, true, (83971/250000)⟩, ⟨67, true, (253063/1000000)⟩, ⟨56, true, (7172/15625)⟩, ⟨46, true, (104273/500000)⟩, ⟨46, false, (21223/40000)⟩, ⟨568, true, (37559/200000)⟩, ⟨356, true, (20463/125000)⟩, ⟨346, true, (23959/200000)⟩, ⟨56, false, (610677/1000000)⟩, ⟨16, true, (54607/250000)⟩, ⟨357, true, (86447/500000)⟩, ⟨347, true, (48789/250000)⟩, ⟨345, false, (272637/500000)⟩, ⟨59, true, (1864/15625)⟩, ⟨125, true, (88321/250000)⟩, ⟨123, true, (172979/500000)⟩, ⟨45, true, (20697/62500)⟩, ⟨38, true, (342141/1000000)⟩, ⟨25, true, (397201/1000000)⟩, ⟨25, false, (312647/500000)⟩, ⟨235, false, (187429/250000)⟩, ⟨68, true, (156141/1000000)⟩, ⟨256, true, (4003/20000)⟩, ⟨246, true, (6469/62500)⟩, ⟨137, true, (38137/200000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨156, false, (722479/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨358, false, (321200918117/605000000000)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 28, 29, 32, 33, 37, 38, 39, 40, 43, 44, 46, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 0, [76, 17, 65], ⟨13, true, (101107/250000)⟩⟩, ⟨.polynomial 40, [77, 10, 6], ⟨37, true, (22759/50000)⟩⟩, ⟨.polynomial 41, [75, 33, 17], ⟨234, true, (316299/1000000)⟩⟩, ⟨.polynomial 61, [76, 33, 17], ⟨235, true, (228427/500000)⟩⟩, ⟨.polynomial 56, [22, 36, 63], ⟨135, true, (456579/1000000)⟩⟩, ⟨.polynomial 44, [12, 62, 60], ⟨569, true, (297441/1000000)⟩⟩, ⟨.polynomial 2, [7, 80, 5, 27, 56], ⟨15, true, (137539/1000000)⟩⟩, ⟨.polynomial 5, [8, 73, 32, 75, 61], ⟨358, true, (131373/1000000)⟩⟩]
def state29 : List Endpoint := [⟨358, true, (131373/1000000)⟩, ⟨15, true, (137539/1000000)⟩, ⟨569, true, (297441/1000000)⟩, ⟨135, true, (456579/1000000)⟩, ⟨235, true, (228427/500000)⟩, ⟨234, true, (316299/1000000)⟩, ⟨37, true, (22759/50000)⟩, ⟨13, true, (101107/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 6, [11, 73, 84, 75, 60], ⟨346, true, (7563/62500)⟩⟩, ⟨.polynomial 7, [10, 74, 85, 4, 61], ⟨356, true, (165699/1000000)⟩⟩, ⟨.polynomial 8, [77, 71, 76, 73, 30], ⟨148, true, (122189/1000000)⟩⟩, ⟨.polynomial 62, [12, 81, 86, 7, 38], ⟨357, true, (87467/500000)⟩⟩, ⟨.polynomial 69, [13, 73, 36, 4, 58], ⟨345, true, (125959/1000000)⟩⟩, ⟨.polynomial 58, [88, 26, 17, 20, 29], ⟨578, true, (100921/1000000)⟩⟩, ⟨.polynomial 45, [90, 22, 24, 79, 16], ⟨16, true, (227821/1000000)⟩⟩, ⟨.polynomial 46, [13, 85, 90, 21, 15], ⟨27, true, (112597/500000)⟩⟩]
def state30 : List Endpoint := [⟨27, true, (112597/500000)⟩, ⟨16, true, (227821/1000000)⟩, ⟨578, true, (100921/1000000)⟩, ⟨345, true, (125959/1000000)⟩, ⟨357, true, (87467/500000)⟩, ⟨148, true, (122189/1000000)⟩, ⟨356, true, (165699/1000000)⟩, ⟨346, true, (7563/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 11, [41, 77, 20, 82, 58], ⟨48, true, (25871/200000)⟩⟩, ⟨.polynomial 47, [39, 93, 25, 95, 47, 16, 70], ⟨126, true, (41369/250000)⟩⟩, ⟨.polynomial 48, [41, 93, 50, 44, 24, 11, 71], ⟨127, true, (11069/62500)⟩⟩, ⟨.polynomial 12, [86, 94, 79, 20, 38, 12, 68], ⟨137, true, (194811/1000000)⟩⟩, ⟨.polynomial 63, [7, 49, 81, 96, 86, 30, 32], ⟨358, true, (2091/15625)⟩⟩, ⟨.polynomial 49, [24, 90, 87, 98, 4, 94, 72], ⟨246, true, (26389/250000)⟩⟩, ⟨.polynomial 13, [23, 91, 1, 99, 26, 95, 73], ⟨256, true, (102447/500000)⟩⟩, ⟨.polynomial 51, [24, 83, 16, 42, 22, 85, 66], ⟨47, true, (7493/50000)⟩⟩]
def state31 : List Endpoint := [⟨47, true, (7493/50000)⟩, ⟨256, true, (102447/500000)⟩, ⟨246, true, (26389/250000)⟩, ⟨358, true, (2091/15625)⟩, ⟨137, true, (194811/1000000)⟩, ⟨127, true, (11069/62500)⟩, ⟨126, true, (41369/250000)⟩, ⟨48, true, (25871/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 52, [102, 86, 21, 99, 27, 94, 24], ⟨24, true, (58513/250000)⟩⟩, ⟨.polynomial 19, [103, 38, 26, 94, 51, 89, 53], ⟨68, true, (80899/500000)⟩⟩, ⟨.polynomial 70, [19, 81, 11, 83, 36, 59, 61], ⟨79, true, (115277/1000000)⟩⟩, ⟨.polynomial 64, [65, 53, 80], ⟨235, false, (364147/500000)⟩⟩, ⟨.polynomial 53, [64, 44, 5], ⟨25, false, (619697/1000000)⟩⟩, ⟨.polynomial 20, [13, 104, 99], ⟨25, true, (205597/500000)⟩⟩, ⟨.polynomial 21, [106, 41, 21], ⟨34, true, (211277/500000)⟩⟩, ⟨.polynomial 65, [29, 106, 19], ⟨35, true, (361557/500000)⟩⟩]
def state32 : List Endpoint := [⟨35, true, (361557/500000)⟩, ⟨34, true, (211277/500000)⟩, ⟨25, true, (205597/500000)⟩, ⟨25, false, (619697/1000000)⟩, ⟨235, false, (364147/500000)⟩, ⟨79, true, (115277/1000000)⟩, ⟨68, true, (80899/500000)⟩, ⟨24, true, (58513/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨35, true, (361557/500000)⟩, ⟨34, true, (211277/500000)⟩, ⟨25, true, (205597/500000)⟩, ⟨25, false, (619697/1000000)⟩, ⟨235, false, (364147/500000)⟩, ⟨79, true, (115277/1000000)⟩, ⟨68, true, (80899/500000)⟩, ⟨24, true, (58513/250000)⟩, ⟨47, true, (7493/50000)⟩, ⟨256, true, (102447/500000)⟩, ⟨246, true, (26389/250000)⟩, ⟨358, true, (2091/15625)⟩, ⟨137, true, (194811/1000000)⟩, ⟨127, true, (11069/62500)⟩, ⟨126, true, (41369/250000)⟩, ⟨48, true, (25871/200000)⟩, ⟨27, true, (112597/500000)⟩, ⟨16, true, (227821/1000000)⟩, ⟨578, true, (100921/1000000)⟩, ⟨345, true, (125959/1000000)⟩, ⟨357, true, (87467/500000)⟩, ⟨148, true, (122189/1000000)⟩, ⟨356, true, (165699/1000000)⟩, ⟨346, true, (7563/62500)⟩, ⟨15, true, (137539/1000000)⟩, ⟨569, true, (297441/1000000)⟩, ⟨37, true, (22759/50000)⟩, ⟨58, true, (79263/200000)⟩, ⟨367, true, (109117/1000000)⟩, ⟨567, true, (111441/1000000)⟩, ⟨67, true, (253063/1000000)⟩, ⟨56, true, (7172/15625)⟩, ⟨56, false, (610677/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 30, 36, 37, 39, 41, 42, 48, 65, 66, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 23, [72, 17, 62], ⟨13, true, (413821/1000000)⟩⟩, ⟨.polynomial 24, [73, 7, 62], ⟨38, true, (173899/500000)⟩⟩, ⟨.polynomial 66, [10, 73, 61], ⟨45, true, (16793/50000)⟩⟩, ⟨.polynomial 25, [72, 13, 26], ⟨234, true, (79891/250000)⟩⟩, ⟨.polynomial 26, [73, 13, 26], ⟨235, true, (463593/1000000)⟩⟩, ⟨.polynomial 27, [74, 19, 67], ⟨123, true, (87869/250000)⟩⟩, ⟨.polynomial 28, [72, 19, 62], ⟨125, true, (11347/31250)⟩⟩, ⟨.polynomial 59, [27, 19, 63], ⟨135, true, (92549/200000)⟩⟩]
def state33 : List Endpoint := [⟨135, true, (92549/200000)⟩, ⟨125, true, (11347/31250)⟩, ⟨123, true, (87869/250000)⟩, ⟨235, true, (463593/1000000)⟩, ⟨234, true, (79891/250000)⟩, ⟨45, true, (16793/50000)⟩, ⟨38, true, (173899/500000)⟩, ⟨13, true, (413821/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 60, [64, 26, 61], ⟨158, true, (286921/1000000)⟩⟩, ⟨.polynomial 67, [35, 57], ⟨78, true, (101419/500000)⟩⟩, ⟨.polynomial 31, [35, 42], ⟨59, true, (29971/250000)⟩⟩, ⟨.polynomial 71, [41, 50], ⟨167, true, (13581/100000)⟩⟩, ⟨.polynomial 68, [31], ⟨135, false, (874041/1000000)⟩⟩, ⟨.polynomial 68, [5], ⟨345, false, (107451/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [17, 80, 85, 30, 87, 64], ⟨37, false, (599461/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [18, 81, 86, 31, 16, 11, 34], ⟨347, true, (49881/250000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (49881/250000)⟩, ⟨37, false, (599461/1000000)⟩, ⟨345, false, (107451/200000)⟩, ⟨135, false, (874041/1000000)⟩, ⟨167, true, (13581/100000)⟩, ⟨59, true, (29971/250000)⟩, ⟨78, true, (101419/500000)⟩, ⟨158, true, (286921/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [19, 82, 87, 32, 16, 11], ⟨357, true, (178093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [67, 39, 48, 89, 16, 41], ⟨16, true, (46261/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [67, 80, 0, 90, 68, 42], ⟨56, false, (305049/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [68, 81, 1, 91, 20, 83], ⟨346, true, (121179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [69, 82, 2, 92, 20, 12], ⟨356, true, (1671/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [70, 83, 3, 93, 65, 8], ⟨156, false, (720717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [71, 84, 4, 94, 49, 33, 13], ⟨568, true, (38477/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, false⟩, [8, 51, 53, 95, 74, 31], ⟨46, false, (105497/200000)⟩⟩]
def state35 : List Endpoint := [⟨46, false, (105497/200000)⟩, ⟨568, true, (38477/200000)⟩, ⟨156, false, (720717/1000000)⟩, ⟨356, true, (1671/10000)⟩, ⟨346, true, (121179/1000000)⟩, ⟨56, false, (305049/500000)⟩, ⟨16, true, (46261/200000)⟩, ⟨357, true, (178093/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [5, 53, 54, 95, 67, 30], ⟨78, false, (279061/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [6, 54, 55, 96, 52, 2], ⟨578, true, (101717/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [68, 87, 91, 95, 33, 27, 41], ⟨46, true, (42947/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [69, 88, 92, 96, 29, 27, 54], ⟨56, true, (7338/15625)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [70, 89, 93, 97, 44, 54, 18], ⟨67, true, (130891/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [71, 90, 94, 98, 95, 12, 3], ⟨567, true, (113129/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [70, 86, 87, 89, 31, 30, 29], ⟨37, true, (466393/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [71, 87, 88, 90, 27, 26, 25], ⟨237, true, (43581/125000)⟩⟩]
def state36 : List Endpoint := [⟨237, true, (43581/125000)⟩, ⟨37, true, (466393/1000000)⟩, ⟨567, true, (113129/1000000)⟩, ⟨67, true, (130891/500000)⟩, ⟨56, true, (7338/15625)⟩, ⟨46, true, (42947/200000)⟩, ⟨578, true, (101717/1000000)⟩, ⟨78, false, (279061/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [72, 88, 89, 91, 12, 11, 94], ⟨367, true, (109907/1000000)⟩⟩, ⟨.polynomial 36, [33, 81], ⟨58, true, (40533/100000)⟩⟩, ⟨.polynomial 37, [106, 7, 14], ⟨34, true, (214457/500000)⟩⟩, ⟨.polynomial 38, [85, 107, 7], ⟨356, false, (313863/1000000)⟩⟩, ⟨.polynomial 39, [5, 107, 19], ⟨35, true, (368743/500000)⟩⟩, ⟨.polynomial 39, [87, 6, 108], ⟨357, false, (158551/500000)⟩⟩, ⟨.polynomial 0, [110, 20, 100], ⟨13, true, (83461/200000)⟩⟩, ⟨.polynomial 41, [108, 49, 19], ⟨234, true, (63947/200000)⟩⟩]
def state37 : List Endpoint := [⟨234, true, (63947/200000)⟩, ⟨13, true, (83461/200000)⟩, ⟨357, false, (158551/500000)⟩, ⟨35, true, (368743/500000)⟩, ⟨356, false, (313863/1000000)⟩, ⟨34, true, (214457/500000)⟩, ⟨58, true, (40533/100000)⟩, ⟨367, true, (109907/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨234, true, (63947/200000)⟩, ⟨13, true, (83461/200000)⟩, ⟨357, false, (158551/500000)⟩, ⟨35, true, (368743/500000)⟩, ⟨356, false, (313863/1000000)⟩, ⟨34, true, (214457/500000)⟩, ⟨58, true, (40533/100000)⟩, ⟨367, true, (109907/1000000)⟩, ⟨237, true, (43581/125000)⟩, ⟨37, true, (466393/1000000)⟩, ⟨567, true, (113129/1000000)⟩, ⟨67, true, (130891/500000)⟩, ⟨56, true, (7338/15625)⟩, ⟨46, true, (42947/200000)⟩, ⟨78, false, (279061/500000)⟩, ⟨46, false, (105497/200000)⟩, ⟨568, true, (38477/200000)⟩, ⟨156, false, (720717/1000000)⟩, ⟨356, true, (1671/10000)⟩, ⟨56, false, (305049/500000)⟩, ⟨357, true, (178093/1000000)⟩, ⟨347, true, (49881/250000)⟩, ⟨345, false, (107451/200000)⟩, ⟨135, false, (874041/1000000)⟩, ⟨167, true, (13581/100000)⟩, ⟨59, true, (29971/250000)⟩, ⟨125, true, (11347/31250)⟩, ⟨123, true, (87869/250000)⟩, ⟨45, true, (16793/50000)⟩, ⟨38, true, (173899/500000)⟩, ⟨25, true, (205597/500000)⟩, ⟨25, false, (619697/1000000)⟩, ⟨235, false, (364147/500000)⟩, ⟨79, true, (115277/1000000)⟩, ⟨68, true, (80899/500000)⟩, ⟨47, true, (7493/50000)⟩, ⟨256, true, (102447/500000)⟩, ⟨137, true, (194811/1000000)⟩, ⟨345, true, (125959/1000000)⟩, ⟨148, true, (122189/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (1039544656743/2200000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 24, 26, 27, 28, 29, 33, 34, 37, 38, 42, 43, 44, 45, 46, 48, 49, 52, 59, 61, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 61, [76, 36, 18], ⟨235, true, (232497/500000)⟩⟩, ⟨.polynomial 56, [21, 38, 64], ⟨135, true, (29119/62500)⟩⟩, ⟨.polynomial 57, [65, 12, 26], ⟨156, true, (341939/1000000)⟩⟩, ⟨.polynomial 72, [83, 15, 33, 82, 60], ⟨26, true, (93459/1000000)⟩⟩, ⟨.polynomial 2, [7, 81, 5, 29, 58], ⟨15, true, (141683/1000000)⟩⟩, ⟨.polynomial 5, [8, 75, 34, 43, 63], ⟨358, true, (16909/125000)⟩⟩, ⟨.polynomial 6, [11, 75, 85, 77, 62], ⟨346, true, (4883/40000)⟩⟩, ⟨.polynomial 7, [10, 76, 86, 5, 63], ⟨356, true, (169571/1000000)⟩⟩]
def state38 : List Endpoint := [⟨356, true, (169571/1000000)⟩, ⟨346, true, (4883/40000)⟩, ⟨358, true, (16909/125000)⟩, ⟨15, true, (141683/1000000)⟩, ⟨26, true, (93459/1000000)⟩, ⟨156, true, (341939/1000000)⟩, ⟨135, true, (29119/62500)⟩, ⟨235, true, (232497/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 73, [13, 73, 36, 78, 30], ⟨48, true, (4137/31250)⟩⟩, ⟨.polynomial 74, [9, 48, 83, 79, 54], ⟨248, true, (23027/200000)⟩⟩, ⟨.polynomial 62, [13, 83, 88, 9, 41], ⟨357, true, (9023/50000)⟩⟩, ⟨.polynomial 69, [14, 76, 39, 5, 61], ⟨345, true, (32521/250000)⟩⟩, ⟨.polynomial 58, [90, 28, 18, 22, 31], ⟨578, true, (20897/200000)⟩⟩, ⟨.polynomial 45, [92, 10, 25, 82, 17], ⟨16, true, (120237/500000)⟩⟩, ⟨.polynomial 46, [23, 87, 92, 22, 16], ⟨27, true, (59759/250000)⟩⟩, ⟨.polynomial 47, [41, 94, 12, 95, 51, 16, 72], ⟨126, true, (172359/1000000)⟩⟩]
def state39 : List Endpoint := [⟨126, true, (172359/1000000)⟩, ⟨27, true, (59759/250000)⟩, ⟨16, true, (120237/500000)⟩, ⟨578, true, (20897/200000)⟩, ⟨345, true, (32521/250000)⟩, ⟨357, true, (9023/50000)⟩, ⟨248, true, (23027/200000)⟩, ⟨48, true, (4137/31250)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 48, [43, 94, 53, 46, 24, 11, 73], ⟨127, true, (185043/1000000)⟩⟩, ⟨.polynomial 12, [88, 95, 81, 20, 38, 12, 70], ⟨137, true, (99663/500000)⟩⟩, ⟨.polynomial 63, [6, 52, 83, 97, 88, 30, 33], ⟨358, true, (139097/1000000)⟩⟩, ⟨.polynomial 75, [84, 28, 0, 54, 89, 97, 33], ⟨345, true, (408/3125)⟩⟩, ⟨.polynomial 49, [25, 92, 90, 16, 11, 96, 75], ⟨246, true, (107369/1000000)⟩⟩, ⟨.polynomial 13, [24, 93, 2, 17, 27, 97, 76], ⟨256, true, (105163/500000)⟩⟩, ⟨.polynomial 51, [25, 86, 17, 43, 23, 88, 45], ⟨47, true, (31043/200000)⟩⟩, ⟨.polynomial 52, [103, 89, 23, 101, 28, 96, 25], ⟨24, true, (246839/1000000)⟩⟩]
def state40 : List Endpoint := [⟨24, true, (246839/1000000)⟩, ⟨47, true, (31043/200000)⟩, ⟨256, true, (105163/500000)⟩, ⟨246, true, (107369/1000000)⟩, ⟨345, true, (408/3125)⟩, ⟨358, true, (139097/1000000)⟩, ⟨137, true, (99663/500000)⟩, ⟨127, true, (185043/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨24, true, (246839/1000000)⟩, ⟨47, true, (31043/200000)⟩, ⟨256, true, (105163/500000)⟩, ⟨246, true, (107369/1000000)⟩, ⟨345, true, (408/3125)⟩, ⟨358, true, (139097/1000000)⟩, ⟨137, true, (99663/500000)⟩, ⟨127, true, (185043/1000000)⟩, ⟨126, true, (172359/1000000)⟩, ⟨27, true, (59759/250000)⟩, ⟨16, true, (120237/500000)⟩, ⟨578, true, (20897/200000)⟩, ⟨357, true, (9023/50000)⟩, ⟨248, true, (23027/200000)⟩, ⟨48, true, (4137/31250)⟩, ⟨356, true, (169571/1000000)⟩, ⟨346, true, (4883/40000)⟩, ⟨15, true, (141683/1000000)⟩, ⟨26, true, (93459/1000000)⟩, ⟨35, true, (368743/500000)⟩, ⟨58, true, (40533/100000)⟩, ⟨367, true, (109907/1000000)⟩, ⟨37, true, (466393/1000000)⟩, ⟨567, true, (113129/1000000)⟩, ⟨67, true, (130891/500000)⟩, ⟨56, true, (7338/15625)⟩, ⟨46, true, (42947/200000)⟩, ⟨568, true, (38477/200000)⟩, ⟨156, false, (720717/1000000)⟩, ⟨56, false, (305049/500000)⟩, ⟨25, true, (205597/500000)⟩, ⟨235, false, (364147/500000)⟩, ⟨79, true, (115277/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 27, 30, 31, 33, 34, 35, 36, 37, 40, 41, 43, 54, 56, 57, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 19, [71, 27, 19, 64, 30, 60, 31], ⟨68, true, (10703/62500)⟩⟩, ⟨.polynomial 76, [31, 52, 3, 33, 19, 54, 30], ⟨279, true, (116667/1000000)⟩⟩, ⟨.polynomial 70, [19, 53, 12, 55, 27, 35, 30], ⟨79, true, (11931/100000)⟩⟩, ⟨.polynomial 64, [40, 33, 52], ⟨235, false, (714301/1000000)⟩⟩, ⟨.polynomial 53, [39, 33, 6], ⟨25, false, (306843/500000)⟩⟩, ⟨.polynomial 20, [14, 74, 70], ⟨25, true, (106259/250000)⟩⟩, ⟨.polynomial 21, [76, 32, 22], ⟨34, true, (42981/100000)⟩⟩, ⟨.polynomial 65, [29, 76, 19], ⟨35, true, (739853/1000000)⟩⟩]
def state41 : List Endpoint := [⟨35, true, (739853/1000000)⟩, ⟨34, true, (42981/100000)⟩, ⟨25, true, (106259/250000)⟩, ⟨25, false, (306843/500000)⟩, ⟨235, false, (714301/1000000)⟩, ⟨79, true, (11931/100000)⟩, ⟨279, true, (116667/1000000)⟩, ⟨68, true, (10703/62500)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 23, [78, 18, 69], ⟨13, true, (213237/500000)⟩⟩, ⟨.polynomial 24, [79, 8, 69], ⟨38, true, (5582/15625)⟩⟩, ⟨.polynomial 66, [11, 79, 68], ⟨45, true, (68243/200000)⟩⟩, ⟨.polynomial 25, [78, 14, 27], ⟨234, true, (80611/250000)⟩⟩, ⟨.polynomial 26, [79, 14, 27], ⟨235, true, (472897/1000000)⟩⟩, ⟨.polynomial 27, [80, 21, 74], ⟨123, true, (358359/1000000)⟩⟩, ⟨.polynomial 28, [79, 21, 69], ⟨125, true, (371043/1000000)⟩⟩, ⟨.polynomial 77, [80, 13, 68], ⟨259, true, (302667/1000000)⟩⟩]
def state42 : List Endpoint := [⟨259, true, (302667/1000000)⟩, ⟨125, true, (371043/1000000)⟩, ⟨123, true, (358359/1000000)⟩, ⟨235, true, (472897/1000000)⟩, ⟨234, true, (80611/250000)⟩, ⟨45, true, (68243/200000)⟩, ⟨38, true, (5582/15625)⟩, ⟨13, true, (213237/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 59, [28, 22, 71], ⟨135, true, (236393/500000)⟩⟩, ⟨.polynomial 60, [72, 28, 69], ⟨158, true, (58097/200000)⟩⟩, ⟨.polynomial 78, [2, 13], ⟨59, true, (1211/10000)⟩⟩, ⟨.polynomial 67, [41, 66], ⟨78, true, (41567/200000)⟩⟩, ⟨.polynomial 71, [44, 58], ⟨167, true, (140489/1000000)⟩⟩, ⟨.polynomial 68, [25], ⟨135, false, (2717/3125)⟩⟩, ⟨.polynomial 68, [5], ⟨345, false, (263607/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [18, 88, 92, 32, 94, 72], ⟨37, false, (596747/1000000)⟩⟩]
def state43 : List Endpoint := [⟨37, false, (596747/1000000)⟩, ⟨345, false, (263607/500000)⟩, ⟨135, false, (2717/3125)⟩, ⟨167, true, (140489/1000000)⟩, ⟨78, true, (41567/200000)⟩, ⟨59, true, (1211/10000)⟩, ⟨158, true, (58097/200000)⟩, ⟨135, true, (236393/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [19, 89, 93, 33, 17, 12, 28], ⟨347, true, (51247/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [20, 90, 94, 34, 17, 12], ⟨357, true, (22973/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [21, 91, 95, 35, 16, 92, 31], ⟨378, true, (193357/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [22, 92, 96, 36, 41, 40, 84], ⟨478, true, (51161/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [77, 43, 53, 98, 19, 45], ⟨16, true, (243541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [77, 90, 0, 99, 78, 46], ⟨56, false, (304757/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [78, 91, 1, 100, 23, 93], ⟨346, true, (61101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [79, 92, 2, 101, 23, 14], ⟨356, true, (85437/500000)⟩⟩]
def state44 : List Endpoint := [⟨356, true, (85437/500000)⟩, ⟨346, true, (61101/500000)⟩, ⟨56, false, (304757/500000)⟩, ⟨16, true, (243541/1000000)⟩, ⟨478, true, (51161/500000)⟩, ⟨378, true, (193357/1000000)⟩, ⟨357, true, (22973/125000)⟩, ⟨347, true, (51247/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [80, 93, 3, 102, 75, 10], ⟨156, false, (717413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [81, 94, 4, 103, 53, 38, 15], ⟨568, true, (24743/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, false⟩, [10, 55, 58, 104, 84, 35], ⟨46, false, (524171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [11, 56, 59, 105, 25, 8], ⟨368, true, (9593/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [6, 59, 60, 105, 78, 35], ⟨78, false, (138487/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [7, 60, 61, 106, 57, 3], ⟨578, true, (105433/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [79, 2, 102, 105, 38, 31, 52], ⟨46, true, (110769/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [80, 3, 103, 106, 33, 31, 59], ⟨56, true, (481473/1000000)⟩⟩]
def state45 : List Endpoint := [⟨56, true, (481473/1000000)⟩, ⟨46, true, (110769/500000)⟩, ⟨578, true, (105433/1000000)⟩, ⟨78, false, (138487/250000)⟩, ⟨368, true, (9593/100000)⟩, ⟨46, false, (524171/1000000)⟩, ⟨568, true, (24743/125000)⟩, ⟨156, false, (717413/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨56, true, (481473/1000000)⟩, ⟨46, true, (110769/500000)⟩, ⟨578, true, (105433/1000000)⟩, ⟨78, false, (138487/250000)⟩, ⟨368, true, (9593/100000)⟩, ⟨46, false, (524171/1000000)⟩, ⟨568, true, (24743/125000)⟩, ⟨156, false, (717413/1000000)⟩, ⟨356, true, (85437/500000)⟩, ⟨346, true, (61101/500000)⟩, ⟨56, false, (304757/500000)⟩, ⟨16, true, (243541/1000000)⟩, ⟨478, true, (51161/500000)⟩, ⟨378, true, (193357/1000000)⟩, ⟨357, true, (22973/125000)⟩, ⟨347, true, (51247/250000)⟩, ⟨37, false, (596747/1000000)⟩, ⟨345, false, (263607/500000)⟩, ⟨135, false, (2717/3125)⟩, ⟨167, true, (140489/1000000)⟩, ⟨78, true, (41567/200000)⟩, ⟨59, true, (1211/10000)⟩, ⟨125, true, (371043/1000000)⟩, ⟨123, true, (358359/1000000)⟩, ⟨235, true, (472897/1000000)⟩, ⟨234, true, (80611/250000)⟩, ⟨45, true, (68243/200000)⟩, ⟨13, true, (213237/500000)⟩, ⟨35, true, (739853/1000000)⟩, ⟨34, true, (42981/100000)⟩, ⟨25, true, (106259/250000)⟩, ⟨25, false, (306843/500000)⟩, ⟨235, false, (714301/1000000)⟩, ⟨79, true, (11931/100000)⟩, ⟨68, true, (10703/62500)⟩, ⟨47, true, (31043/200000)⟩, ⟨256, true, (105163/500000)⟩, ⟨246, true, (107369/1000000)⟩, ⟨345, true, (408/3125)⟩, ⟨137, true, (99663/500000)⟩, ⟨27, true, (59759/250000)⟩, ⟨37, true, (466393/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 41, 42, 43, 44, 46, 49, 62, 73, 74, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [49, 4, 69, 71, 40, 41, 20], ⟨67, true, (135111/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [50, 5, 70, 72, 71, 15, 3], ⟨567, true, (28787/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [49, 63, 64, 66, 31, 30, 29], ⟨37, true, (478829/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [50, 64, 65, 67, 28, 27, 26], ⟨237, true, (88313/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [51, 65, 66, 68, 13, 12, 70], ⟨367, true, (1107/10000)⟩⟩, ⟨.polynomial 36, [33, 59], ⟨58, true, (414713/1000000)⟩⟩, ⟨.polynomial 37, [80, 7, 15], ⟨34, true, (21837/50000)⟩⟩, ⟨.polynomial 38, [63, 81, 7], ⟨356, false, (151011/500000)⟩⟩]
def state46 : List Endpoint := [⟨356, false, (151011/500000)⟩, ⟨34, true, (21837/50000)⟩, ⟨58, true, (414713/1000000)⟩, ⟨367, true, (1107/10000)⟩, ⟨237, true, (88313/250000)⟩, ⟨37, true, (478829/1000000)⟩, ⟨567, true, (28787/250000)⟩, ⟨67, true, (135111/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 39, [5, 81, 22], ⟨35, true, (755613/1000000)⟩⟩, ⟨.polynomial 39, [65, 6, 82], ⟨357, false, (152333/500000)⟩⟩, ⟨.polynomial 0, [84, 21, 76], ⟨13, true, (429541/1000000)⟩⟩, ⟨.polynomial 40, [27, 85, 6], ⟨67, false, (393047/1000000)⟩⟩, ⟨.polynomial 79, [86, 46, 16], ⟨38, true, (180089/500000)⟩⟩, ⟨.polynomial 41, [84, 50, 22], ⟨234, true, (322571/1000000)⟩⟩, ⟨.polynomial 61, [85, 50, 22], ⟨235, true, (2371/5000)⟩⟩, ⟨.polynomial 56, [29, 54, 76], ⟨135, true, (47611/100000)⟩⟩]
def state47 : List Endpoint := [⟨135, true, (47611/100000)⟩, ⟨235, true, (2371/5000)⟩, ⟨234, true, (322571/1000000)⟩, ⟨38, true, (180089/500000)⟩, ⟨67, false, (393047/1000000)⟩, ⟨13, true, (429541/1000000)⟩, ⟨357, false, (152333/500000)⟩, ⟨35, true, (755613/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 57, [77, 14, 35], ⟨156, true, (348637/1000000)⟩⟩, ⟨.polynomial 72, [92, 17, 47, 91, 73], ⟨26, true, (12023/125000)⟩⟩, ⟨.polynomial 2, [9, 90, 7, 39, 71], ⟨15, true, (18259/125000)⟩⟩, ⟨.polynomial 5, [10, 86, 6, 57, 76], ⟨358, true, (35293/250000)⟩⟩, ⟨.polynomial 6, [13, 86, 94, 88, 75], ⟨346, true, (61589/500000)⟩⟩, ⟨.polynomial 7, [12, 87, 95, 5, 76], ⟨356, true, (173563/1000000)⟩⟩, ⟨.polynomial 80, [96, 35, 9, 17, 38], ⟨368, true, (24237/250000)⟩⟩, ⟨.polynomial 73, [16, 86, 49, 90, 40], ⟨48, true, (13723/100000)⟩⟩]
def state48 : List Endpoint := [⟨48, true, (13723/100000)⟩, ⟨368, true, (24237/250000)⟩, ⟨356, true, (173563/1000000)⟩, ⟨346, true, (61589/500000)⟩, ⟨358, true, (35293/250000)⟩, ⟨15, true, (18259/125000)⟩, ⟨26, true, (12023/125000)⟩, ⟨156, true, (348637/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 8, [92, 87, 91, 89, 41], ⟨148, true, (1011/8000)⟩⟩, ⟨.polynomial 62, [16, 95, 98, 10, 56], ⟨357, true, (186369/1000000)⟩⟩, ⟨.polynomial 69, [17, 89, 52, 6, 76], ⟨345, true, (135131/1000000)⟩⟩, ⟨.polynomial 58, [100, 33, 21, 25, 37], ⟨578, true, (108549/1000000)⟩⟩, ⟨.polynomial 45, [102, 11, 28, 94, 20], ⟨16, true, (255611/1000000)⟩⟩, ⟨.polynomial 46, [26, 99, 102, 25, 19], ⟨27, true, (126997/500000)⟩⟩, ⟨.polynomial 47, [52, 104, 13, 105, 66, 19, 86], ⟨126, true, (35887/200000)⟩⟩, ⟨.polynomial 48, [54, 104, 70, 61, 27, 12, 87], ⟨127, true, (193553/1000000)⟩⟩]
def state49 : List Endpoint := [⟨127, true, (193553/1000000)⟩, ⟨126, true, (35887/200000)⟩, ⟨27, true, (126997/500000)⟩, ⟨16, true, (255611/1000000)⟩, ⟨578, true, (108549/1000000)⟩, ⟨345, true, (135131/1000000)⟩, ⟨357, true, (186369/1000000)⟩, ⟨148, true, (1011/8000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨127, true, (193553/1000000)⟩, ⟨126, true, (35887/200000)⟩, ⟨27, true, (126997/500000)⟩, ⟨16, true, (255611/1000000)⟩, ⟨578, true, (108549/1000000)⟩, ⟨345, true, (135131/1000000)⟩, ⟨357, true, (186369/1000000)⟩, ⟨148, true, (1011/8000)⟩, ⟨48, true, (13723/100000)⟩, ⟨368, true, (24237/250000)⟩, ⟨356, true, (173563/1000000)⟩, ⟨346, true, (61589/500000)⟩, ⟨15, true, (18259/125000)⟩, ⟨26, true, (12023/125000)⟩, ⟨234, true, (322571/1000000)⟩, ⟨67, false, (393047/1000000)⟩, ⟨13, true, (429541/1000000)⟩, ⟨357, false, (152333/500000)⟩, ⟨35, true, (755613/1000000)⟩, ⟨34, true, (21837/50000)⟩, ⟨58, true, (414713/1000000)⟩, ⟨367, true, (1107/10000)⟩, ⟨37, true, (478829/1000000)⟩, ⟨567, true, (28787/250000)⟩, ⟨67, true, (135111/500000)⟩, ⟨56, true, (481473/1000000)⟩, ⟨46, true, (110769/500000)⟩, ⟨78, false, (138487/250000)⟩, ⟨46, false, (524171/1000000)⟩, ⟨568, true, (24743/125000)⟩, ⟨156, false, (717413/1000000)⟩, ⟨56, false, (304757/500000)⟩, ⟨478, true, (51161/500000)⟩, ⟨347, true, (51247/250000)⟩, ⟨135, false, (2717/3125)⟩, ⟨25, true, (106259/250000)⟩, ⟨235, false, (714301/1000000)⟩, ⟨79, true, (11931/100000)⟩, ⟨68, true, (10703/62500)⟩, ⟨47, true, (31043/200000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 35, 37, 38, 39, 42, 44, 47, 50, 62, 64, 65, 66, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 12, [66, 71, 60, 18, 33, 12, 50], ⟨137, true, (40839/200000)⟩⟩, ⟨.polynomial 81, [61, 21, 33, 13, 8, 72, 51], ⟨178, true, (9459/100000)⟩⟩, ⟨.polynomial 63, [7, 40, 63, 74, 67, 27, 30], ⟨358, true, (18259/125000)⟩⟩, ⟨.polynomial 75, [64, 25, 0, 42, 68, 74, 30], ⟨345, true, (136931/1000000)⟩⟩, ⟨.polynomial 49, [23, 71, 69, 17, 12, 73, 56], ⟨246, true, (54947/500000)⟩⟩, ⟨.polynomial 13, [23, 72, 2, 18, 25, 74, 57], ⟨256, true, (13543/62500)⟩⟩, ⟨.polynomial 51, [24, 66, 18, 39, 22, 68, 40], ⟨47, true, (161209/1000000)⟩⟩, ⟨.polynomial 52, [80, 69, 21, 78, 26, 75, 24], ⟨24, true, (260169/1000000)⟩⟩]
def state50 : List Endpoint := [⟨24, true, (260169/1000000)⟩, ⟨47, true, (161209/1000000)⟩, ⟨256, true, (13543/62500)⟩, ⟨246, true, (54947/500000)⟩, ⟨345, true, (136931/1000000)⟩, ⟨358, true, (18259/125000)⟩, ⟨178, true, (9459/100000)⟩, ⟨137, true, (40839/200000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 19, [81, 37, 26, 75, 43, 17, 44], ⟨68, true, (90919/500000)⟩⟩, ⟨.polynomial 76, [44, 65, 3, 46, 22, 66, 40], ⟨279, true, (121943/1000000)⟩⟩, ⟨.polynomial 70, [22, 66, 13, 67, 35, 50, 40], ⟨79, true, (124163/1000000)⟩⟩, ⟨.polynomial 64, [55, 46, 65], ⟨235, false, (700459/1000000)⟩⟩, ⟨.polynomial 53, [54, 43, 6], ⟨25, false, (30337/50000)⟩⟩, ⟨.polynomial 20, [15, 84, 81], ⟨25, true, (219997/500000)⟩⟩, ⟨.polynomial 21, [86, 40, 25], ⟨34, true, (109429/250000)⟩⟩, ⟨.polynomial 65, [37, 86, 21], ⟨35, true, (379099/500000)⟩⟩]
def state51 : List Endpoint := [⟨35, true, (379099/500000)⟩, ⟨34, true, (109429/250000)⟩, ⟨25, true, (219997/500000)⟩, ⟨25, false, (30337/50000)⟩, ⟨235, false, (700459/1000000)⟩, ⟨79, true, (124163/1000000)⟩, ⟨279, true, (121943/1000000)⟩, ⟨68, true, (90919/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 23, [88, 19, 80], ⟨13, true, (441611/1000000)⟩⟩, ⟨.polynomial 24, [89, 8, 26], ⟨38, true, (185893/500000)⟩⟩, ⟨.polynomial 66, [11, 89, 80], ⟨45, true, (347209/1000000)⟩⟩, ⟨.polynomial 25, [88, 14, 30], ⟨234, true, (40759/125000)⟩⟩, ⟨.polynomial 26, [89, 14, 30], ⟨235, true, (483251/1000000)⟩⟩, ⟨.polynomial 27, [90, 22, 85], ⟨123, true, (73087/200000)⟩⟩, ⟨.polynomial 82, [91, 89, 31], ⟨238, true, (70737/250000)⟩⟩, ⟨.polynomial 28, [91, 23, 82], ⟨125, true, (379553/1000000)⟩⟩]
def state52 : List Endpoint := [⟨125, true, (379553/1000000)⟩, ⟨238, true, (70737/250000)⟩, ⟨123, true, (73087/200000)⟩, ⟨235, true, (483251/1000000)⟩, ⟨234, true, (40759/125000)⟩, ⟨45, true, (347209/1000000)⟩, ⟨38, true, (185893/500000)⟩, ⟨13, true, (441611/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 77, [92, 14, 81], ⟨259, true, (307943/1000000)⟩⟩, ⟨.polynomial 59, [31, 24, 84], ⟨135, true, (120891/250000)⟩⟩, ⟨.polynomial 60, [85, 30, 24], ⟨158, true, (296139/1000000)⟩⟩, ⟨.polynomial 78, [2, 14], ⟨59, true, (62651/500000)⟩⟩, ⟨.polynomial 67, [50, 80], ⟨78, true, (213377/1000000)⟩⟩, ⟨.polynomial 83, [32, 44], ⟨17, true, (78701/500000)⟩⟩, ⟨.polynomial 68, [26], ⟨135, false, (863069/1000000)⟩⟩, ⟨.polynomial 68, [5], ⟨345, false, (129109/250000)⟩⟩]
def state53 : List Endpoint := [⟨345, false, (129109/250000)⟩, ⟨135, false, (863069/1000000)⟩, ⟨17, true, (78701/500000)⟩, ⟨78, true, (213377/1000000)⟩, ⟨59, true, (62651/500000)⟩, ⟨158, true, (296139/1000000)⟩, ⟨135, true, (120891/250000)⟩, ⟨259, true, (307943/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨345, false, (129109/250000)⟩, ⟨135, false, (863069/1000000)⟩, ⟨17, true, (78701/500000)⟩, ⟨78, true, (213377/1000000)⟩, ⟨59, true, (62651/500000)⟩, ⟨158, true, (296139/1000000)⟩, ⟨135, true, (120891/250000)⟩, ⟨125, true, (379553/1000000)⟩, ⟨238, true, (70737/250000)⟩, ⟨123, true, (73087/200000)⟩, ⟨235, true, (483251/1000000)⟩, ⟨234, true, (40759/125000)⟩, ⟨45, true, (347209/1000000)⟩, ⟨38, true, (185893/500000)⟩, ⟨13, true, (441611/1000000)⟩, ⟨35, true, (379099/500000)⟩, ⟨34, true, (109429/250000)⟩, ⟨25, true, (219997/500000)⟩, ⟨25, false, (30337/50000)⟩, ⟨235, false, (700459/1000000)⟩, ⟨79, true, (124163/1000000)⟩, ⟨68, true, (90919/500000)⟩, ⟨24, true, (260169/1000000)⟩, ⟨47, true, (161209/1000000)⟩, ⟨256, true, (13543/62500)⟩, ⟨246, true, (54947/500000)⟩, ⟨345, true, (136931/1000000)⟩, ⟨358, true, (18259/125000)⟩, ⟨137, true, (40839/200000)⟩, ⟨27, true, (126997/500000)⟩, ⟨48, true, (13723/100000)⟩, ⟨356, true, (173563/1000000)⟩, ⟨15, true, (18259/125000)⟩, ⟨58, true, (414713/1000000)⟩, ⟨367, true, (1107/10000)⟩, ⟨37, true, (478829/1000000)⟩, ⟨567, true, (28787/250000)⟩, ⟨67, true, (135111/500000)⟩, ⟨56, true, (481473/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 34, 40, 42, 44, 52, 53, 54, 55, 56, 57, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [18, 65, 68, 29, 16, 11, 26], ⟨347, true, (8481/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [19, 66, 69, 30, 16, 11], ⟨357, true, (190287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [20, 67, 70, 31, 15, 10, 29], ⟨378, true, (201649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [55, 34, 41, 72, 17, 35], ⟨16, true, (258083/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [56, 2, 72, 39, 56], ⟨37, false, (74151/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [57, 3, 73, 40, 57], ⟨57, false, (207379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [57, 67, 2, 75, 22, 69], ⟨346, true, (30829/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [58, 68, 3, 76, 22, 13], ⟨356, true, (87489/500000)⟩⟩]
def state54 : List Endpoint := [⟨356, true, (87489/500000)⟩, ⟨346, true, (30829/250000)⟩, ⟨57, false, (207379/1000000)⟩, ⟨37, false, (74151/125000)⟩, ⟨16, true, (258083/1000000)⟩, ⟨378, true, (201649/1000000)⟩, ⟨357, true, (190287/1000000)⟩, ⟨347, true, (8481/40000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [59, 69, 4, 77, 20, 34, 68], ⟨456, true, (9329/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [60, 70, 5, 78, 42, 36, 14], ⟨568, true, (12817/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, false⟩, [5, 44, 47, 79, 63, 33], ⟨46, false, (52029/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [6, 45, 48, 80, 63, 5], ⟨56, false, (60803/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,5, false⟩, [7, 46, 49, 81, 29, 31, 77], ⟨256, false, (181621/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [8, 47, 50, 82, 26, 10], ⟨368, true, (100993/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [2, 50, 51, 82, 60, 35], ⟨78, false, (54863/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [3, 51, 52, 83, 29, 16, 76], ⟨137, false, (469757/1000000)⟩⟩]
def state55 : List Endpoint := [⟨137, false, (469757/1000000)⟩, ⟨78, false, (54863/100000)⟩, ⟨368, true, (100993/1000000)⟩, ⟨256, false, (181621/500000)⟩, ⟨56, false, (60803/100000)⟩, ⟨46, false, (52029/100000)⟩, ⟨568, true, (12817/62500)⟩, ⟨456, true, (9329/50000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [4, 52, 53, 84, 28, 7], ⟨457, true, (94291/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [5, 53, 54, 85, 50, 7], ⟨578, true, (6869/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [63, 4, 82, 84, 40, 34, 48], ⟨46, true, (46071/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [64, 5, 83, 85, 36, 34, 52], ⟨56, true, (123577/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [65, 6, 84, 86, 49, 55, 23], ⟨67, true, (139901/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [66, 7, 85, 87, 28, 27, 26], ⟨156, true, (355793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [67, 8, 86, 88, 87, 20, 4], ⟨567, true, (117503/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [66, 80, 81, 6, 39, 38, 37], ⟨37, true, (491347/1000000)⟩⟩]
def state56 : List Endpoint := [⟨37, true, (491347/1000000)⟩, ⟨567, true, (117503/1000000)⟩, ⟨156, true, (355793/1000000)⟩, ⟨67, true, (139901/500000)⟩, ⟨56, true, (123577/250000)⟩, ⟨46, true, (46071/200000)⟩, ⟨578, true, (6869/62500)⟩, ⟨457, true, (94291/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [67, 81, 82, 7, 35, 34, 33], ⟨237, true, (89663/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [68, 82, 83, 8, 18, 17, 86], ⟨367, true, (111563/1000000)⟩⟩, ⟨.polynomial 36, [41, 76], ⟨58, true, (106249/250000)⟩⟩, ⟨.polynomial 37, [96, 8, 20], ⟨34, true, (446671/1000000)⟩⟩, ⟨.polynomial 38, [80, 97, 8], ⟨356, false, (289187/1000000)⟩⟩, ⟨.polynomial 39, [5, 97, 27], ⟨35, true, (387317/500000)⟩⟩, ⟨.polynomial 39, [82, 6, 98], ⟨357, false, (73037/250000)⟩⟩, ⟨.polynomial 0, [100, 27, 92], ⟨13, true, (444083/1000000)⟩⟩]
def state57 : List Endpoint := [⟨13, true, (444083/1000000)⟩, ⟨357, false, (73037/250000)⟩, ⟨35, true, (387317/500000)⟩, ⟨356, false, (289187/1000000)⟩, ⟨34, true, (446671/1000000)⟩, ⟨58, true, (106249/250000)⟩, ⟨367, true, (111563/1000000)⟩, ⟨237, true, (89663/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 79, [101, 53, 18], ⟨38, true, (375831/1000000)⟩⟩, ⟨.polynomial 84, [56, 101, 16], ⟨45, true, (697/2000)⟩⟩, ⟨.polynomial 41, [100, 59, 27], ⟨234, true, (32621/100000)⟩⟩, ⟨.polynomial 61, [101, 59, 27], ⟨235, true, (242333/500000)⟩⟩, ⟨.polynomial 56, [34, 64, 93], ⟨135, true, (243741/500000)⟩⟩, ⟨.polynomial 72, [107, 17, 54, 106, 89], ⟨26, true, (99133/1000000)⟩⟩, ⟨.polynomial 2, [8, 105, 6, 42, 87], ⟨15, true, (76259/500000)⟩⟩, ⟨.polynomial 5, [9, 101, 6, 65, 92], ⟨358, true, (148643/1000000)⟩⟩]
def state58 : List Endpoint := [⟨358, true, (148643/1000000)⟩, ⟨15, true, (76259/500000)⟩, ⟨26, true, (99133/1000000)⟩, ⟨135, true, (243741/500000)⟩, ⟨235, true, (242333/500000)⟩, ⟨234, true, (32621/100000)⟩, ⟨45, true, (697/2000)⟩, ⟨38, true, (375831/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨358, true, (148643/1000000)⟩, ⟨15, true, (76259/500000)⟩, ⟨26, true, (99133/1000000)⟩, ⟨135, true, (243741/500000)⟩, ⟨235, true, (242333/500000)⟩, ⟨234, true, (32621/100000)⟩, ⟨45, true, (697/2000)⟩, ⟨38, true, (375831/1000000)⟩, ⟨13, true, (444083/1000000)⟩, ⟨357, false, (73037/250000)⟩, ⟨35, true, (387317/500000)⟩, ⟨356, false, (289187/1000000)⟩, ⟨34, true, (446671/1000000)⟩, ⟨58, true, (106249/250000)⟩, ⟨367, true, (111563/1000000)⟩, ⟨237, true, (89663/250000)⟩, ⟨37, true, (491347/1000000)⟩, ⟨567, true, (117503/1000000)⟩, ⟨156, true, (355793/1000000)⟩, ⟨67, true, (139901/500000)⟩, ⟨56, true, (123577/250000)⟩, ⟨46, true, (46071/200000)⟩, ⟨137, false, (469757/1000000)⟩, ⟨78, false, (54863/100000)⟩, ⟨256, false, (181621/500000)⟩, ⟨56, false, (60803/100000)⟩, ⟨46, false, (52029/100000)⟩, ⟨568, true, (12817/62500)⟩, ⟨456, true, (9329/50000)⟩, ⟨37, false, (74151/125000)⟩, ⟨378, true, (201649/1000000)⟩, ⟨347, true, (8481/40000)⟩, ⟨345, false, (129109/250000)⟩, ⟨135, false, (863069/1000000)⟩, ⟨17, true, (78701/500000)⟩, ⟨125, true, (379553/1000000)⟩, ⟨123, true, (73087/200000)⟩, ⟨25, true, (219997/500000)⟩, ⟨25, false, (30337/50000)⟩, ⟨235, false, (700459/1000000)⟩, ⟨79, true, (124163/1000000)⟩, ⟨256, true, (13543/62500)⟩, ⟨137, true, (40839/200000)⟩, ⟨149, true, (1/5)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 27, 28, 29, 30, 31, 35, 37, 39, 40, 41, 42, 47, 49, 57, 58, 59, 60, 64, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 6, [12, 64, 72, 66, 55], ⟨346, true, (62289/500000)⟩⟩, ⟨.polynomial 7, [11, 65, 73, 4, 56], ⟨356, true, (88923/500000)⟩⟩, ⟨.polynomial 80, [74, 32, 9, 16, 31], ⟨368, true, (51147/500000)⟩⟩, ⟨.polynomial 73, [15, 66, 9, 68, 35], ⟨48, true, (71597/500000)⟩⟩, ⟨.polynomial 62, [14, 72, 75, 8, 42], ⟨357, true, (193023/1000000)⟩⟩, ⟨.polynomial 69, [15, 68, 11, 5, 55], ⟨345, true, (141293/1000000)⟩⟩, ⟨.polynomial 85, [12, 23, 77, 34, 31], ⟨457, true, (47943/500000)⟩⟩, ⟨.polynomial 58, [78, 34, 20, 24, 32], ⟨578, true, (113497/1000000)⟩⟩]
def state59 : List Endpoint := [⟨578, true, (113497/1000000)⟩, ⟨457, true, (47943/500000)⟩, ⟨345, true, (141293/1000000)⟩, ⟨357, true, (193023/1000000)⟩, ⟨48, true, (71597/500000)⟩, ⟨368, true, (51147/500000)⟩, ⟨356, true, (88923/500000)⟩, ⟨346, true, (62289/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 86, [16, 51, 78, 74, 59], ⟨139, true, (21497/125000)⟩⟩, ⟨.polynomial 87, [11, 36, 29, 76, 33], ⟨68, true, (182523/1000000)⟩⟩, ⟨.polynomial 45, [82, 28, 30, 74, 21], ⟨16, true, (54677/200000)⟩⟩, ⟨.polynomial 46, [27, 79, 82, 26, 20], ⟨27, true, (270581/1000000)⟩⟩, ⟨.polynomial 88, [28, 74, 46, 43, 34], ⟨47, true, (168317/1000000)⟩⟩, ⟨.polynomial 47, [48, 85, 31, 86, 54, 21, 69], ⟨126, true, (18781/100000)⟩⟩, ⟨.polynomial 48, [50, 85, 56, 51, 29, 15, 70], ⟨127, true, (203687/1000000)⟩⟩, ⟨.polynomial 12, [81, 86, 77, 25, 46, 16, 67], ⟨137, true, (210229/1000000)⟩⟩]
def state60 : List Endpoint := [⟨137, true, (210229/1000000)⟩, ⟨127, true, (203687/1000000)⟩, ⟨126, true, (18781/100000)⟩, ⟨47, true, (168317/1000000)⟩, ⟨27, true, (270581/1000000)⟩, ⟨16, true, (54677/200000)⟩, ⟨68, true, (182523/1000000)⟩, ⟨139, true, (21497/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 63, [10, 6, 79, 88, 81, 36, 42], ⟨358, true, (77273/500000)⟩⟩, ⟨.polynomial 75, [80, 33, 0, 4, 82, 88, 40], ⟨345, true, (36617/250000)⟩⟩, ⟨.polynomial 49, [30, 85, 83, 20, 14, 87, 72], ⟨246, true, (14123/125000)⟩⟩, ⟨.polynomial 13, [29, 86, 2, 21, 32, 88, 73], ⟨256, true, (111867/500000)⟩⟩, ⟨.polynomial 51, [30, 82, 21, 51, 28, 13, 53], ⟨47, true, (6811/40000)⟩⟩, ⟨.polynomial 52, [94, 14, 26, 92, 33, 89, 30], ⟨24, true, (69139/250000)⟩⟩, ⟨.polynomial 89, [85, 56, 35, 84, 18, 83, 74], ⟨178, true, (97797/1000000)⟩⟩, ⟨.polynomial 19, [96, 50, 33, 90, 60, 20, 62], ⟨68, true, (194331/1000000)⟩⟩]
def state61 : List Endpoint := [⟨68, true, (194331/1000000)⟩, ⟨178, true, (97797/1000000)⟩, ⟨24, true, (69139/250000)⟩, ⟨47, true, (6811/40000)⟩, ⟨256, true, (111867/500000)⟩, ⟨246, true, (14123/125000)⟩, ⟨345, true, (36617/250000)⟩, ⟨358, true, (77273/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨68, true, (194331/1000000)⟩, ⟨178, true, (97797/1000000)⟩, ⟨24, true, (69139/250000)⟩, ⟨47, true, (6811/40000)⟩, ⟨256, true, (111867/500000)⟩, ⟨246, true, (14123/125000)⟩, ⟨345, true, (36617/250000)⟩, ⟨358, true, (77273/500000)⟩, ⟨137, true, (210229/1000000)⟩, ⟨127, true, (203687/1000000)⟩, ⟨126, true, (18781/100000)⟩, ⟨27, true, (270581/1000000)⟩, ⟨16, true, (54677/200000)⟩, ⟨139, true, (21497/125000)⟩, ⟨578, true, (113497/1000000)⟩, ⟨457, true, (47943/500000)⟩, ⟨357, true, (193023/1000000)⟩, ⟨48, true, (71597/500000)⟩, ⟨368, true, (51147/500000)⟩, ⟨356, true, (88923/500000)⟩, ⟨346, true, (62289/500000)⟩, ⟨15, true, (76259/500000)⟩, ⟨26, true, (99133/1000000)⟩, ⟨58, true, (106249/250000)⟩, ⟨367, true, (111563/1000000)⟩, ⟨37, true, (491347/1000000)⟩, ⟨567, true, (117503/1000000)⟩, ⟨67, true, (139901/500000)⟩, ⟨56, true, (123577/250000)⟩, ⟨46, true, (46071/200000)⟩, ⟨56, false, (60803/100000)⟩, ⟨25, true, (219997/500000)⟩, ⟨79, true, (124163/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨26, false, (106957/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨125, false, (10524993257/12600200000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 37, 38, 40, 41, 43, 44, 45, 49, 61, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 76, [31, 48, 4, 32, 22, 49, 30], ⟨279, true, (32037/250000)⟩⟩, ⟨.polynomial 64, [37, 32, 47], ⟨235, false, (685501/1000000)⟩⟩, ⟨.polynomial 90, [33, 37, 40], ⟨15, false, (64431/100000)⟩⟩, ⟨.polynomial 53, [37, 33, 7], ⟨25, false, (59821/100000)⟩⟩, ⟨.polynomial 20, [15, 65, 62], ⟨25, true, (456581/1000000)⟩⟩, ⟨.polynomial 21, [67, 34, 25], ⟨34, true, (447933/1000000)⟩⟩, ⟨.polynomial 65, [31, 67, 22], ⟨35, true, (77737/100000)⟩⟩, ⟨.polynomial 65, [53, 68, 23], ⟨37, false, (73809/125000)⟩⟩]
def state62 : List Endpoint := [⟨37, false, (73809/125000)⟩, ⟨35, true, (77737/100000)⟩, ⟨34, true, (447933/1000000)⟩, ⟨25, true, (456581/1000000)⟩, ⟨25, false, (59821/100000)⟩, ⟨15, false, (64431/100000)⟩, ⟨235, false, (685501/1000000)⟩, ⟨279, true, (32037/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 23, [70, 20, 62], ⟨13, true, (91877/200000)⟩⟩, ⟨.polynomial 91, [71, 1, 33], ⟨67, false, (385909/1000000)⟩⟩, ⟨.polynomial 24, [72, 10, 28], ⟨38, true, (3117/8000)⟩⟩, ⟨.polynomial 66, [14, 72, 26], ⟨45, true, (359161/1000000)⟩⟩, ⟨.polynomial 25, [71, 17, 32], ⟨234, true, (165281/500000)⟩⟩, ⟨.polynomial 26, [72, 17, 32], ⟨235, true, (24729/50000)⟩⟩, ⟨.polynomial 27, [73, 24, 68], ⟨123, true, (37381/100000)⟩⟩, ⟨.polynomial 82, [74, 72, 33], ⟨238, true, (144147/500000)⟩⟩]
def state63 : List Endpoint := [⟨238, true, (144147/500000)⟩, ⟨123, true, (37381/100000)⟩, ⟨235, true, (24729/50000)⟩, ⟨234, true, (165281/500000)⟩, ⟨45, true, (359161/1000000)⟩, ⟨38, true, (3117/8000)⟩, ⟨67, false, (385909/1000000)⟩, ⟨13, true, (91877/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 28, [74, 25, 67], ⟨125, true, (389687/1000000)⟩⟩, ⟨.polynomial 77, [75, 16, 66], ⟨259, true, (78537/250000)⟩⟩, ⟨.polynomial 59, [34, 26, 69], ⟨135, true, (124063/250000)⟩⟩, ⟨.polynomial 92, [34, 71, 70], ⟨145, true, (140943/500000)⟩⟩, ⟨.polynomial 60, [71, 34, 21], ⟨158, true, (152147/500000)⟩⟩, ⟨.polynomial 78, [3, 17], ⟨59, true, (65223/500000)⟩⟩, ⟨.polynomial 83, [34, 12], ⟨17, true, (34051/200000)⟩⟩, ⟨.polynomial 32, [3], ⟨134, false, (359057/500000)⟩⟩]
def state64 : List Endpoint := [⟨134, false, (359057/500000)⟩, ⟨17, true, (34051/200000)⟩, ⟨59, true, (65223/500000)⟩, ⟨158, true, (152147/500000)⟩, ⟨145, true, (140943/500000)⟩, ⟨135, true, (124063/250000)⟩, ⟨259, true, (78537/250000)⟩, ⟨125, true, (389687/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 68, [30], ⟨135, false, (213383/250000)⟩⟩, ⟨.polynomial 68, [6], ⟨345, false, (125937/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [22, 84, 87, 37, 20, 13, 32], ⟨347, true, (110977/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [23, 85, 88, 38, 20, 13], ⟨357, true, (98871/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [24, 86, 89, 39, 17, 12, 35], ⟨378, true, (42377/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [75, 48, 57, 91, 20, 50], ⟨16, true, (275257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 49, 58, 92, 90, 43, 80], ⟨169, true, (137539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [77, 3, 92, 56, 77], ⟨37, false, (585753/1000000)⟩⟩]
def state65 : List Endpoint := [⟨37, false, (585753/1000000)⟩, ⟨169, true, (137539/1000000)⟩, ⟨16, true, (275257/1000000)⟩, ⟨378, true, (42377/200000)⟩, ⟨357, true, (98871/500000)⟩, ⟨347, true, (110977/500000)⟩, ⟨345, false, (125937/250000)⟩, ⟨135, false, (213383/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [78, 4, 93, 57, 78], ⟨57, false, (93703/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [78, 87, 3, 95, 27, 89], ⟨346, true, (24951/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [79, 88, 4, 96, 27, 15], ⟨356, true, (179467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [80, 89, 5, 97, 23, 41, 15], ⟨456, true, (611/3125)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [81, 90, 6, 98, 33, 11], ⟨156, false, (351889/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [82, 91, 7, 99, 60, 44, 16], ⟨568, true, (53439/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, false⟩, [6, 62, 65, 100, 85, 41], ⟨46, false, (256837/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [7, 63, 66, 101, 85, 6], ⟨56, false, (12003/20000)⟩⟩]
def state66 : List Endpoint := [⟨56, false, (12003/20000)⟩, ⟨46, false, (256837/500000)⟩, ⟨568, true, (53439/250000)⟩, ⟨156, false, (351889/500000)⟩, ⟨456, true, (611/3125)⟩, ⟨356, true, (179467/1000000)⟩, ⟨346, true, (24951/200000)⟩, ⟨57, false, (93703/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 2,5, false⟩, [8, 64, 67, 102, 35, 38, 98], ⟨256, false, (344377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [9, 65, 68, 103, 30, 12], ⟨368, true, (107849/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [2, 68, 69, 103, 82, 42], ⟨78, false, (10779/20000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [3, 69, 70, 104, 77, 2], ⟨267, false, (265469/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [4, 70, 71, 105, 35, 19, 98], ⟨137, false, (449801/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [5, 71, 72, 106, 33, 9], ⟨457, true, (100617/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [6, 72, 73, 107, 69, 8], ⟨578, true, (116333/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [86, 5, 104, 106, 49, 41, 64], ⟨46, true, (24177/100000)⟩⟩]
def state67 : List Endpoint := [⟨46, true, (24177/100000)⟩, ⟨578, true, (116333/1000000)⟩, ⟨457, true, (100617/1000000)⟩, ⟨137, false, (449801/1000000)⟩, ⟨267, false, (265469/1000000)⟩, ⟨78, false, (10779/20000)⟩, ⟨368, true, (107849/1000000)⟩, ⟨256, false, (344377/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨46, true, (24177/100000)⟩, ⟨578, true, (116333/1000000)⟩, ⟨457, true, (100617/1000000)⟩, ⟨137, false, (449801/1000000)⟩, ⟨267, false, (265469/1000000)⟩, ⟨78, false, (10779/20000)⟩, ⟨368, true, (107849/1000000)⟩, ⟨256, false, (344377/1000000)⟩, ⟨56, false, (12003/20000)⟩, ⟨46, false, (256837/500000)⟩, ⟨568, true, (53439/250000)⟩, ⟨156, false, (351889/500000)⟩, ⟨456, true, (611/3125)⟩, ⟨356, true, (179467/1000000)⟩, ⟨346, true, (24951/200000)⟩, ⟨37, false, (585753/1000000)⟩, ⟨169, true, (137539/1000000)⟩, ⟨16, true, (275257/1000000)⟩, ⟨378, true, (42377/200000)⟩, ⟨357, true, (98871/500000)⟩, ⟨347, true, (110977/500000)⟩, ⟨345, false, (125937/250000)⟩, ⟨134, false, (359057/500000)⟩, ⟨17, true, (34051/200000)⟩, ⟨59, true, (65223/500000)⟩, ⟨158, true, (152147/500000)⟩, ⟨135, true, (124063/250000)⟩, ⟨125, true, (389687/1000000)⟩, ⟨123, true, (37381/100000)⟩, ⟨235, true, (24729/50000)⟩, ⟨234, true, (165281/500000)⟩, ⟨13, true, (91877/200000)⟩, ⟨35, true, (77737/100000)⟩, ⟨34, true, (447933/1000000)⟩, ⟨25, true, (456581/1000000)⟩, ⟨25, false, (59821/100000)⟩, ⟨235, false, (685501/1000000)⟩, ⟨68, true, (194331/1000000)⟩, ⟨178, true, (97797/1000000)⟩, ⟨47, true, (6811/40000)⟩, ⟨256, true, (111867/500000)⟩, ⟨246, true, (14123/125000)⟩, ⟨345, true, (36617/250000)⟩, ⟨58, true, (106249/250000)⟩, ⟨149, true, (1/5)⟩, ⟨26, false, (106957/500000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 31, 33, 34, 35, 39, 41, 42, 43, 44, 46, 48, 49, 51, 52, 53, 54, 71, 81, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [48, 6, 66, 68, 34, 32, 43], ⟨56, true, (508467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [49, 7, 67, 69, 28, 27, 26], ⟨156, true, (366733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [50, 8, 68, 70, 69, 21, 3], ⟨567, true, (60241/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [50, 63, 64, 5, 36, 35, 34], ⟨37, true, (12611/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 64, 65, 6, 4, 3, 21], ⟨67, true, (145923/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [52, 65, 66, 7, 35, 34, 33], ⟨237, true, (36541/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [53, 66, 67, 8, 20, 19, 69], ⟨367, true, (112543/1000000)⟩⟩, ⟨.polynomial 36, [39, 60], ⟨58, true, (435743/1000000)⟩⟩]
def state68 : List Endpoint := [⟨58, true, (435743/1000000)⟩, ⟨367, true, (112543/1000000)⟩, ⟨237, true, (36541/100000)⟩, ⟨67, true, (145923/500000)⟩, ⟨37, true, (12611/25000)⟩, ⟨567, true, (60241/500000)⟩, ⟨156, true, (366733/1000000)⟩, ⟨56, true, (508467/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 37, [79, 8, 22], ⟨34, true, (18381/40000)⟩⟩, ⟨.polynomial 38, [64, 80, 8], ⟨356, false, (68757/250000)⟩⟩, ⟨.polynomial 39, [6, 80, 29], ⟨35, true, (397591/500000)⟩⟩, ⟨.polynomial 39, [66, 7, 81], ⟨357, false, (55811/200000)⟩⟩, ⟨.polynomial 0, [83, 29, 75], ⟨13, true, (461257/1000000)⟩⟩, ⟨.polynomial 79, [84, 50, 19], ⟨38, true, (19759/50000)⟩⟩, ⟨.polynomial 84, [53, 84, 16], ⟨45, true, (90973/250000)⟩⟩, ⟨.polynomial 41, [83, 56, 29], ⟨234, true, (330739/1000000)⟩⟩]
def state69 : List Endpoint := [⟨234, true, (330739/1000000)⟩, ⟨45, true, (90973/250000)⟩, ⟨38, true, (19759/50000)⟩, ⟨13, true, (461257/1000000)⟩, ⟨357, false, (55811/200000)⟩, ⟨35, true, (397591/500000)⟩, ⟨356, false, (68757/250000)⟩, ⟨34, true, (18381/40000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 61, [84, 56, 29], ⟨235, true, (496201/1000000)⟩⟩, ⟨.polynomial 93, [19, 78, 77], ⟨145, true, (286617/1000000)⟩⟩, ⟨.polynomial 94, [78, 19, 56], ⟨158, true, (30713/100000)⟩⟩, ⟨.polynomial 44, [16, 77, 76], ⟨569, true, (153241/500000)⟩⟩, ⟨.polynomial 72, [92, 19, 54, 91, 75], ⟨26, true, (20479/200000)⟩⟩, ⟨.polynomial 2, [10, 90, 8, 45, 73], ⟨15, true, (32041/200000)⟩⟩, ⟨.polynomial 5, [11, 86, 8, 64, 78], ⟨358, true, (158667/1000000)⟩⟩, ⟨.polynomial 6, [14, 86, 94, 88, 77], ⟨346, true, (126389/1000000)⟩⟩]
def state70 : List Endpoint := [⟨346, true, (126389/1000000)⟩, ⟨358, true, (158667/1000000)⟩, ⟨15, true, (32041/200000)⟩, ⟨26, true, (20479/200000)⟩, ⟨569, true, (153241/500000)⟩, ⟨158, true, (30713/100000)⟩, ⟨145, true, (286617/1000000)⟩, ⟨235, true, (496201/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 95, [13, 17, 95, 43, 39], ⟨356, true, (11511/62500)⟩⟩, ⟨.polynomial 80, [96, 43, 11, 18, 40], ⟨368, true, (1712/15625)⟩⟩, ⟨.polynomial 73, [17, 88, 11, 90, 47], ⟨48, true, (9501/62500)⟩⟩, ⟨.polynomial 8, [92, 89, 91, 9, 48], ⟨148, true, (33417/250000)⟩⟩, ⟨.polynomial 62, [17, 95, 98, 11, 63], ⟨357, true, (200763/1000000)⟩⟩, ⟨.polynomial 69, [18, 91, 14, 6, 78], ⟨345, true, (30049/200000)⟩⟩, ⟨.polynomial 85, [15, 27, 100, 42, 38], ⟨457, true, (2067/20000)⟩⟩, ⟨.polynomial 58, [101, 41, 23, 28, 39], ⟨578, true, (603/5000)⟩⟩]
def state71 : List Endpoint := [⟨578, true, (603/5000)⟩, ⟨457, true, (2067/20000)⟩, ⟨345, true, (30049/200000)⟩, ⟨357, true, (200763/1000000)⟩, ⟨148, true, (33417/250000)⟩, ⟨48, true, (9501/62500)⟩, ⟨368, true, (1712/15625)⟩, ⟨356, true, (11511/62500)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 86, [19, 76, 101, 97, 82], ⟨139, true, (88269/500000)⟩⟩, ⟨.polynomial 87, [12, 43, 32, 99, 40], ⟨68, true, (200869/1000000)⟩⟩, ⟨.polynomial 45, [105, 32, 33, 97, 24], ⟨16, true, (147973/500000)⟩⟩, ⟨.polynomial 96, [103, 33, 75, 98, 25], ⟨126, true, (12479/62500)⟩⟩, ⟨.polynomial 46, [32, 103, 106, 30, 24], ⟨27, true, (72473/250000)⟩⟩, ⟨.polynomial 88, [33, 98, 60, 57, 40], ⟨47, true, (188309/1000000)⟩⟩, ⟨.polynomial 12, [103, 108, 99, 27, 58, 16, 89], ⟨137, true, (108833/500000)⟩⟩, ⟨.polynomial 63, [9, 5, 101, 110, 103, 38, 48], ⟨358, true, (167647/1000000)⟩⟩]
def state72 : List Endpoint := [⟨358, true, (167647/1000000)⟩, ⟨137, true, (108833/500000)⟩, ⟨47, true, (188309/1000000)⟩, ⟨27, true, (72473/250000)⟩, ⟨126, true, (12479/62500)⟩, ⟨16, true, (147973/500000)⟩, ⟨68, true, (200869/1000000)⟩, ⟨139, true, (88269/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨358, true, (167647/1000000)⟩, ⟨137, true, (108833/500000)⟩, ⟨47, true, (188309/1000000)⟩, ⟨27, true, (72473/250000)⟩, ⟨126, true, (12479/62500)⟩, ⟨16, true, (147973/500000)⟩, ⟨139, true, (88269/500000)⟩, ⟨578, true, (603/5000)⟩, ⟨457, true, (2067/20000)⟩, ⟨357, true, (200763/1000000)⟩, ⟨148, true, (33417/250000)⟩, ⟨48, true, (9501/62500)⟩, ⟨368, true, (1712/15625)⟩, ⟨356, true, (11511/62500)⟩, ⟨346, true, (126389/1000000)⟩, ⟨15, true, (32041/200000)⟩, ⟨26, true, (20479/200000)⟩, ⟨569, true, (153241/500000)⟩, ⟨158, true, (30713/100000)⟩, ⟨145, true, (286617/1000000)⟩, ⟨234, true, (330739/1000000)⟩, ⟨45, true, (90973/250000)⟩, ⟨38, true, (19759/50000)⟩, ⟨13, true, (461257/1000000)⟩, ⟨357, false, (55811/200000)⟩, ⟨35, true, (397591/500000)⟩, ⟨356, false, (68757/250000)⟩, ⟨34, true, (18381/40000)⟩, ⟨58, true, (435743/1000000)⟩, ⟨367, true, (112543/1000000)⟩, ⟨237, true, (36541/100000)⟩, ⟨67, true, (145923/500000)⟩, ⟨37, true, (12611/25000)⟩, ⟨567, true, (60241/500000)⟩, ⟨56, true, (508467/1000000)⟩, ⟨267, false, (265469/1000000)⟩, ⟨78, false, (10779/20000)⟩, ⟨56, false, (12003/20000)⟩, ⟨568, true, (53439/250000)⟩, ⟨156, false, (351889/500000)⟩, ⟨456, true, (611/3125)⟩, ⟨37, false, (585753/1000000)⟩, ⟨169, true, (137539/1000000)⟩, ⟨378, true, (42377/200000)⟩, ⟨134, false, (359057/500000)⟩, ⟨17, true, (34051/200000)⟩, ⟨25, true, (456581/1000000)⟩, ⟨235, false, (685501/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 44, 45, 48, 50, 51, 52, 55, 56, 58, 62, 63, 74, 76, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 75, [63, 32, 0, 2, 65, 71, 36], ⟨345, true, (40417/250000)⟩⟩, ⟨.polynomial 97, [43, 72, 18, 46, 62, 32, 40], ⟨79, true, (130883/1000000)⟩⟩, ⟨.polynomial 49, [29, 69, 67, 18, 13, 71, 57], ⟨246, true, (58537/500000)⟩⟩, ⟨.polynomial 13, [28, 70, 3, 19, 31, 72, 58], ⟨256, true, (232121/1000000)⟩⟩, ⟨.polynomial 98, [31, 72, 3, 7, 25, 34, 61], ⟨247, true, (126967/500000)⟩⟩, ⟨.polynomial 99, [26, 69, 24, 77, 20, 19, 31], ⟨14, true, (29359/100000)⟩⟩, ⟨.polynomial 100, [21, 18, 24, 78, 34, 70, 32], ⟨18, true, (19689/62500)⟩⟩, ⟨.polynomial 101, [32, 69, 16, 1, 78, 73, 48], ⟨145, true, (11853/40000)⟩⟩]
def state73 : List Endpoint := [⟨145, true, (11853/40000)⟩, ⟨18, true, (19689/62500)⟩, ⟨14, true, (29359/100000)⟩, ⟨247, true, (126967/500000)⟩, ⟨256, true, (232121/1000000)⟩, ⟨246, true, (58537/500000)⟩, ⟨79, true, (130883/1000000)⟩, ⟨345, true, (40417/250000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 102, [40, 18, 51, 2, 30, 70, 52], ⟨78, true, (231699/1000000)⟩⟩, ⟨.polynomial 17, [82, 49, 34, 6, 55, 23, 56], ⟨46, true, (246513/1000000)⟩⟩, ⟨.polynomial 52, [83, 18, 30, 81, 37, 78, 34], ⟨24, true, (74453/250000)⟩⟩, ⟨.polynomial 103, [34, 71, 17, 82, 81, 20, 65], ⟨157, true, (93153/1000000)⟩⟩, ⟨.polynomial 89, [75, 57, 40, 74, 23, 0, 65], ⟨178, true, (511/5000)⟩⟩, ⟨.polynomial 19, [86, 51, 38, 80, 59, 25, 60], ⟨68, true, (104929/500000)⟩⟩, ⟨.polynomial 76, [60, 73, 10, 12, 30, 74, 51], ⟨279, true, (137241/1000000)⟩⟩, ⟨.polynomial 64, [64, 61, 72], ⟨235, false, (334457/500000)⟩⟩]
def state74 : List Endpoint := [⟨235, false, (334457/500000)⟩, ⟨279, true, (137241/1000000)⟩, ⟨68, true, (104929/500000)⟩, ⟨178, true, (511/5000)⟩, ⟨157, true, (93153/1000000)⟩, ⟨24, true, (74453/250000)⟩, ⟨46, true, (246513/1000000)⟩, ⟨78, true, (231699/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨235, false, (334457/500000)⟩, ⟨279, true, (137241/1000000)⟩, ⟨68, true, (104929/500000)⟩, ⟨178, true, (511/5000)⟩, ⟨157, true, (93153/1000000)⟩, ⟨24, true, (74453/250000)⟩, ⟨46, true, (246513/1000000)⟩, ⟨78, true, (231699/1000000)⟩, ⟨145, true, (11853/40000)⟩, ⟨18, true, (19689/62500)⟩, ⟨247, true, (126967/500000)⟩, ⟨256, true, (232121/1000000)⟩, ⟨246, true, (58537/500000)⟩, ⟨345, true, (40417/250000)⟩, ⟨358, true, (167647/1000000)⟩, ⟨137, true, (108833/500000)⟩, ⟨47, true, (188309/1000000)⟩, ⟨27, true, (72473/250000)⟩, ⟨126, true, (12479/62500)⟩, ⟨16, true, (147973/500000)⟩, ⟨578, true, (603/5000)⟩, ⟨457, true, (2067/20000)⟩, ⟨357, true, (200763/1000000)⟩, ⟨48, true, (9501/62500)⟩, ⟨368, true, (1712/15625)⟩, ⟨356, true, (11511/62500)⟩, ⟨346, true, (126389/1000000)⟩, ⟨15, true, (32041/200000)⟩, ⟨367, true, (112543/1000000)⟩, ⟨67, true, (145923/500000)⟩, ⟨37, true, (12611/25000)⟩, ⟨567, true, (60241/500000)⟩, ⟨56, true, (508467/1000000)⟩, ⟨267, false, (265469/1000000)⟩, ⟨56, false, (12003/20000)⟩, ⟨26, false, (106957/500000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨579, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 45, 47, 48, 49, 50, 51, 53, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 53, [35, 34, 11], ⟨25, false, (581943/1000000)⟩⟩, ⟨.polynomial 20, [18, 56, 53], ⟨25, true, (118973/250000)⟩⟩, ⟨.polynomial 21, [58, 8, 28], ⟨34, true, (232951/500000)⟩⟩, ⟨.polynomial 65, [33, 58, 25], ⟨35, true, (798203/1000000)⟩⟩, ⟨.polynomial 65, [47, 59, 26], ⟨37, false, (145683/250000)⟩⟩, ⟨.polynomial 23, [61, 24, 53], ⟨13, true, (240973/500000)⟩⟩, ⟨.polynomial 91, [62, 1, 34], ⟨67, false, (377189/1000000)⟩⟩, ⟨.polynomial 24, [63, 9, 31], ⟨38, true, (206213/500000)⟩⟩]
def state75 : List Endpoint := [⟨38, true, (206213/500000)⟩, ⟨67, false, (377189/1000000)⟩, ⟨13, true, (240973/500000)⟩, ⟨37, false, (145683/250000)⟩, ⟨35, true, (798203/1000000)⟩, ⟨34, true, (232951/500000)⟩, ⟨25, true, (118973/250000)⟩, ⟨25, false, (581943/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 66, [24, 63, 29], ⟨45, true, (384659/1000000)⟩⟩, ⟨.polynomial 104, [64, 16, 29], ⟨58, true, (445299/1000000)⟩⟩, ⟨.polynomial 25, [63, 22, 36], ⟨234, true, (336463/1000000)⟩⟩, ⟨.polynomial 26, [64, 22, 36], ⟨235, true, (509297/1000000)⟩⟩, ⟨.polynomial 27, [65, 30, 60], ⟨123, true, (6026/15625)⟩⟩, ⟨.polynomial 82, [66, 64, 37], ⟨238, true, (18473/62500)⟩⟩, ⟨.polynomial 77, [66, 15, 59], ⟨259, true, (323241/1000000)⟩⟩, ⟨.polynomial 59, [37, 30, 19], ⟨135, true, (255791/500000)⟩⟩]
def state76 : List Endpoint := [⟨135, true, (255791/500000)⟩, ⟨259, true, (323241/1000000)⟩, ⟨238, true, (18473/62500)⟩, ⟨123, true, (6026/15625)⟩, ⟨235, true, (509297/1000000)⟩, ⟨234, true, (336463/1000000)⟩, ⟨58, true, (445299/1000000)⟩, ⟨45, true, (384659/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 60, [20, 36, 19], ⟨158, true, (315953/1000000)⟩⟩, ⟨.polynomial 78, [2, 16], ⟨59, true, (69681/500000)⟩⟩, ⟨.polynomial 83, [37, 11], ⟨17, true, (46707/250000)⟩⟩, ⟨.polynomial 105, [29, 52], ⟨467, true, (94019/500000)⟩⟩, ⟨.polynomial 32, [28], ⟨134, false, (28147/40000)⟩⟩, ⟨.polynomial 68, [34], ⟨135, false, (209583/250000)⟩⟩, ⟨.polynomial 68, [6], ⟨345, false, (244209/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [22, 75, 78, 40, 20, 12, 36], ⟨347, true, (238221/1000000)⟩⟩]
def state77 : List Endpoint := [⟨347, true, (238221/1000000)⟩, ⟨345, false, (244209/500000)⟩, ⟨135, false, (209583/250000)⟩, ⟨134, false, (28147/40000)⟩, ⟨467, true, (94019/500000)⟩, ⟨17, true, (46707/250000)⟩, ⟨59, true, (69681/500000)⟩, ⟨158, true, (315953/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [23, 76, 79, 41, 20, 12], ⟨357, true, (4179/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [24, 77, 80, 42, 17, 11, 39], ⟨378, true, (227207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [69, 51, 58, 82, 20, 53], ⟨16, true, (148291/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [70, 2, 82, 57, 70], ⟨37, false, (114909/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [71, 3, 83, 58, 71], ⟨57, false, (32621/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [71, 77, 2, 85, 20, 42, 37], ⟨456, true, (6627/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [72, 78, 3, 86, 20, 44, 13], ⟨568, true, (227669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,4, false⟩, [3, 59, 60, 87, 75, 47], ⟨46, false, (10063/20000)⟩⟩]
def state78 : List Endpoint := [⟨46, false, (10063/20000)⟩, ⟨568, true, (227669/1000000)⟩, ⟨456, true, (6627/31250)⟩, ⟨57, false, (32621/200000)⟩, ⟨37, false, (114909/200000)⟩, ⟨16, true, (148291/500000)⟩, ⟨378, true, (227207/1000000)⟩, ⟨357, true, (4179/20000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [4, 60, 61, 88, 75, 3], ⟨56, false, (589331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,5, false⟩, [5, 61, 62, 89, 31, 33, 85], ⟨256, false, (321339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [6, 62, 63, 90, 31, 10], ⟨346, true, (129821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [7, 63, 64, 91, 31, 10], ⟨356, true, (7607/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [8, 64, 65, 92, 28, 10], ⟨368, true, (29391/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,4, true⟩, [4, 68, 66, 92, 76, 43], ⟨47, false, (8023/20000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [5, 69, 67, 93, 76, 40], ⟨78, false, (32867/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [6, 70, 68, 94, 33, 17, 87], ⟨137, false, (421447/1000000)⟩⟩]
def state79 : List Endpoint := [⟨137, false, (421447/1000000)⟩, ⟨78, false, (32867/62500)⟩, ⟨47, false, (8023/20000)⟩, ⟨368, true, (29391/250000)⟩, ⟨356, true, (7607/40000)⟩, ⟨346, true, (129821/1000000)⟩, ⟨256, false, (321339/1000000)⟩, ⟨56, false, (589331/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨137, false, (421447/1000000)⟩, ⟨78, false, (32867/62500)⟩, ⟨47, false, (8023/20000)⟩, ⟨368, true, (29391/250000)⟩, ⟨356, true, (7607/40000)⟩, ⟨346, true, (129821/1000000)⟩, ⟨256, false, (321339/1000000)⟩, ⟨56, false, (589331/1000000)⟩, ⟨46, false, (10063/20000)⟩, ⟨568, true, (227669/1000000)⟩, ⟨456, true, (6627/31250)⟩, ⟨37, false, (114909/200000)⟩, ⟨16, true, (148291/500000)⟩, ⟨378, true, (227207/1000000)⟩, ⟨357, true, (4179/20000)⟩, ⟨347, true, (238221/1000000)⟩, ⟨345, false, (244209/500000)⟩, ⟨134, false, (28147/40000)⟩, ⟨467, true, (94019/500000)⟩, ⟨17, true, (46707/250000)⟩, ⟨59, true, (69681/500000)⟩, ⟨123, true, (6026/15625)⟩, ⟨235, true, (509297/1000000)⟩, ⟨234, true, (336463/1000000)⟩, ⟨58, true, (445299/1000000)⟩, ⟨45, true, (384659/1000000)⟩, ⟨13, true, (240973/500000)⟩, ⟨35, true, (798203/1000000)⟩, ⟨34, true, (232951/500000)⟩, ⟨25, true, (118973/250000)⟩, ⟨25, false, (581943/1000000)⟩, ⟨235, false, (334457/500000)⟩, ⟨68, true, (104929/500000)⟩, ⟨157, true, (93153/1000000)⟩, ⟨24, true, (74453/250000)⟩, ⟨18, true, (19689/62500)⟩, ⟨256, true, (232121/1000000)⟩, ⟨345, true, (40417/250000)⟩, ⟨137, true, (108833/500000)⟩, ⟨47, true, (188309/1000000)⟩, ⟨48, true, (9501/62500)⟩, ⟨67, true, (145923/500000)⟩, ⟨567, true, (60241/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52743206361/63001000000)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 27, 28, 29, 30, 31, 34, 36, 37, 38, 39, 40, 42, 44, 45, 49, 51, 53, 55, 56, 63, 69, 71, 75, 76, 77, 78, 80, 81, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [7, 42, 41, 60, 25, 10], ⟨457, true, (14013/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [8, 43, 42, 61, 25, 10], ⟨578, true, (126963/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [47, 5, 58, 60, 36, 30, 42], ⟨46, true, (258917/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [48, 6, 59, 61, 32, 30, 27], ⟨56, true, (529323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [49, 7, 60, 62, 61, 18, 2], ⟨567, true, (7823/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [49, 38, 56, 4, 33, 32, 31], ⟨37, true, (524031/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [50, 39, 57, 5, 3, 2, 18], ⟨67, true, (155561/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [51, 40, 58, 6, 47, 31, 42], ⟨78, true, (11649/50000)⟩⟩]
def state80 : List Endpoint := [⟨78, true, (11649/50000)⟩, ⟨67, true, (155561/500000)⟩, ⟨37, true, (524031/1000000)⟩, ⟨567, true, (7823/62500)⟩, ⟨56, true, (529323/1000000)⟩, ⟨46, true, (258917/1000000)⟩, ⟨578, true, (126963/1000000)⟩, ⟨457, true, (14013/125000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [52, 41, 59, 7, 31, 30, 29], ⟨237, true, (187419/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [53, 42, 60, 8, 14, 13, 62], ⟨367, true, (2879/25000)⟩⟩, ⟨.polynomial 37, [71, 7, 15], ⟨34, true, (240869/500000)⟩⟩, ⟨.polynomial 38, [60, 72, 7], ⟨356, false, (63543/250000)⟩⟩, ⟨.polynomial 39, [6, 72, 26], ⟨35, true, (825981/1000000)⟩⟩, ⟨.polynomial 39, [62, 7, 73], ⟨357, false, (32433/125000)⟩⟩, ⟨.polynomial 0, [75, 26, 67], ⟨13, true, (241291/500000)⟩⟩, ⟨.polynomial 40, [26, 76, 5], ⟨67, false, (73277/200000)⟩⟩]
def state81 : List Endpoint := [⟨67, false, (73277/200000)⟩, ⟨13, true, (241291/500000)⟩, ⟨357, false, (32433/125000)⟩, ⟨35, true, (825981/1000000)⟩, ⟨356, false, (63543/250000)⟩, ⟨34, true, (240869/500000)⟩, ⟨367, true, (2879/25000)⟩, ⟨237, true, (187419/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 79, [77, 48, 19], ⟨38, true, (210211/500000)⟩⟩, ⟨.polynomial 84, [56, 77, 16], ⟨45, true, (393413/1000000)⟩⟩, ⟨.polynomial 106, [78, 10, 16], ⟨58, true, (452943/1000000)⟩⟩, ⟨.polynomial 61, [77, 55, 23], ⟨235, true, (16103/31250)⟩⟩, ⟨.polynomial 56, [34, 58, 53], ⟨135, true, (519769/1000000)⟩⟩, ⟨.polynomial 93, [20, 72, 54], ⟨145, true, (298257/1000000)⟩⟩, ⟨.polynomial 72, [84, 18, 51, 83, 71], ⟨26, true, (106657/1000000)⟩⟩, ⟨.polynomial 2, [10, 82, 8, 43, 70], ⟨15, true, (172089/1000000)⟩⟩]
def state82 : List Endpoint := [⟨15, true, (172089/1000000)⟩, ⟨26, true, (106657/1000000)⟩, ⟨145, true, (298257/1000000)⟩, ⟨135, true, (519769/1000000)⟩, ⟨235, true, (16103/31250)⟩, ⟨58, true, (452943/1000000)⟩, ⟨45, true, (393413/1000000)⟩, ⟨38, true, (210211/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨15, true, (172089/1000000)⟩, ⟨26, true, (106657/1000000)⟩, ⟨145, true, (298257/1000000)⟩, ⟨135, true, (519769/1000000)⟩, ⟨235, true, (16103/31250)⟩, ⟨58, true, (452943/1000000)⟩, ⟨45, true, (393413/1000000)⟩, ⟨38, true, (210211/500000)⟩, ⟨67, false, (73277/200000)⟩, ⟨357, false, (32433/125000)⟩, ⟨35, true, (825981/1000000)⟩, ⟨356, false, (63543/250000)⟩, ⟨34, true, (240869/500000)⟩, ⟨367, true, (2879/25000)⟩, ⟨237, true, (187419/500000)⟩, ⟨67, true, (155561/500000)⟩, ⟨37, true, (524031/1000000)⟩, ⟨567, true, (7823/62500)⟩, ⟨56, true, (529323/1000000)⟩, ⟨137, false, (421447/1000000)⟩, ⟨78, false, (32867/62500)⟩, ⟨47, false, (8023/20000)⟩, ⟨256, false, (321339/1000000)⟩, ⟨56, false, (589331/1000000)⟩, ⟨46, false, (10063/20000)⟩, ⟨568, true, (227669/1000000)⟩, ⟨37, false, (114909/200000)⟩, ⟨378, true, (227207/1000000)⟩, ⟨357, true, (4179/20000)⟩, ⟨347, true, (238221/1000000)⟩, ⟨345, false, (244209/500000)⟩, ⟨134, false, (28147/40000)⟩, ⟨467, true, (94019/500000)⟩, ⟨17, true, (46707/250000)⟩, ⟨25, false, (581943/1000000)⟩, ⟨235, false, (334457/500000)⟩, ⟨345, true, (40417/250000)⟩, ⟨26, false, (106957/500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (142348999/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52345970749/63001000000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 24, 25, 26, 30, 31, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 54, 55, 61, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 5, [10, 46, 7, 36, 42], ⟨358, true, (10891/62500)⟩⟩, ⟨.polynomial 107, [13, 14, 53, 30, 27], ⟨346, true, (67559/500000)⟩⟩, ⟨.polynomial 7, [12, 47, 54, 5, 13], ⟨13, true, (492401/1000000)⟩⟩, ⟨.polynomial 95, [13, 16, 55, 31, 29], ⟨356, true, (199379/1000000)⟩⟩, ⟨.polynomial 8, [51, 48, 50, 6, 34], ⟨148, true, (1751/12500)⟩⟩, ⟨.polynomial 62, [15, 54, 56, 9, 14], ⟨25, true, (96151/200000)⟩⟩, ⟨.polynomial 62, [16, 55, 57, 10, 40], ⟨357, true, (53587/250000)⟩⟩, ⟨.polynomial 69, [17, 51, 13, 6, 46], ⟨345, true, (82927/500000)⟩⟩]
def state83 : List Endpoint := [⟨345, true, (82927/500000)⟩, ⟨357, true, (53587/250000)⟩, ⟨25, true, (96151/200000)⟩, ⟨148, true, (1751/12500)⟩, ⟨356, true, (199379/1000000)⟩, ⟨13, true, (492401/1000000)⟩, ⟨346, true, (67559/500000)⟩, ⟨358, true, (10891/62500)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 58, [59, 33, 13, 25, 31], ⟨578, true, (4129/31250)⟩⟩, ⟨.polynomial 87, [10, 34, 27, 57, 31], ⟨68, true, (5719/25000)⟩⟩, ⟨.polynomial 108, [60, 35, 58, 6, 32], ⟨368, true, (123593/1000000)⟩⟩, ⟨.polynomial 46, [27, 60, 62, 25, 20], ⟨27, true, (161091/500000)⟩⟩, ⟨.polynomial 88, [28, 55, 45, 41, 31], ⟨47, true, (5531/25000)⟩⟩, ⟨.polynomial 88, [29, 56, 46, 42, 34], ⟨137, true, (116217/500000)⟩⟩, ⟨.polynomial 109, [65, 0, 47, 7, 40], ⟨157, true, (26831/250000)⟩⟩, ⟨.polynomial 110, [2, 32, 66, 47, 23], ⟨457, true, (7707/62500)⟩⟩]
def state84 : List Endpoint := [⟨457, true, (7707/62500)⟩, ⟨157, true, (26831/250000)⟩, ⟨137, true, (116217/500000)⟩, ⟨47, true, (5531/25000)⟩, ⟨27, true, (161091/500000)⟩, ⟨368, true, (123593/1000000)⟩, ⟨68, true, (5719/25000)⟩, ⟨578, true, (4129/31250)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 111, [1, 28, 59, 26, 0, 13, 42], ⟨145, true, (41171/125000)⟩⟩, ⟨.polynomial 63, [9, 7, 61, 69, 63, 35, 41], ⟨358, true, (190433/1000000)⟩⟩, ⟨.polynomial 75, [62, 34, 0, 5, 64, 69, 38], ⟨345, true, (94619/500000)⟩⟩, ⟨.polynomial 112, [61, 41, 0, 20, 25, 69, 29], ⟨246, false, (15907/62500)⟩⟩, ⟨.polynomial 13, [30, 68, 2, 21, 25, 70, 42], ⟨38, true, (86669/200000)⟩⟩, ⟨.polynomial 13, [31, 69, 3, 22, 26, 71, 61], ⟨256, true, (245537/1000000)⟩⟩, ⟨.polynomial 113, [3, 70, 66, 72, 68, 0, 2], ⟨358, true, (192851/1000000)⟩⟩, ⟨.polynomial 99, [29, 68, 6, 75, 23, 21, 34], ⟨14, true, (355943/1000000)⟩⟩]
def state85 : List Endpoint := [⟨14, true, (355943/1000000)⟩, ⟨358, true, (192851/1000000)⟩, ⟨256, true, (245537/1000000)⟩, ⟨38, true, (86669/200000)⟩, ⟨246, false, (15907/62500)⟩, ⟨345, true, (94619/500000)⟩, ⟨358, true, (190433/1000000)⟩, ⟨145, true, (41171/125000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨14, true, (355943/1000000)⟩, ⟨358, true, (192851/1000000)⟩, ⟨256, true, (245537/1000000)⟩, ⟨38, true, (86669/200000)⟩, ⟨27, true, (161091/500000)⟩, ⟨368, true, (123593/1000000)⟩, ⟨578, true, (4129/31250)⟩, ⟨357, true, (53587/250000)⟩, ⟨25, true, (96151/200000)⟩, ⟨148, true, (1751/12500)⟩, ⟨356, true, (199379/1000000)⟩, ⟨35, true, (825981/1000000)⟩, ⟨367, true, (2879/25000)⟩, ⟨67, true, (155561/500000)⟩, ⟨37, true, (524031/1000000)⟩, ⟨56, false, (589331/1000000)⟩, ⟨568, true, (227669/1000000)⟩, ⟨378, true, (227207/1000000)⟩, ⟨134, false, (28147/40000)⟩, ⟨235, false, (334457/500000)⟩, ⟨26, false, (106957/500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨35, false, (220/251)⟩, ⟨147, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 12, 13, 15, 17, 18, 19, 20, 34, 37, 39, 40, 47, 49, 51, 55, 59, 61, 62, 65, 67, 72, 73, 74, 75, 76, 77] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 102, [14, 9, 17, 0, 3, 23, 18], ⟨78, true, (276519/1000000)⟩⟩, ⟨.polynomial 19, [30, 17, 12, 25, 9, 6, 20], ⟨68, true, (235317/1000000)⟩⟩, ⟨.polynomial 53, [22, 17, 4], ⟨25, false, (139427/250000)⟩⟩, ⟨.polynomial 20, [7, 30, 28], ⟨25, true, (254091/500000)⟩⟩, ⟨.polynomial 65, [18, 31, 11], ⟨35, true, (831379/1000000)⟩⟩, ⟨.polynomial 24, [33, 3, 10], ⟨38, true, (45191/100000)⟩⟩, ⟨.polynomial 104, [33, 5, 12], ⟨58, true, (501647/1000000)⟩⟩, ⟨.polynomial 26, [33, 9, 17], ⟨235, true, (134479/250000)⟩⟩]
def state86 : List Endpoint := [⟨235, true, (134479/250000)⟩, ⟨58, true, (501647/1000000)⟩, ⟨38, true, (45191/100000)⟩, ⟨35, true, (831379/1000000)⟩, ⟨25, true, (254091/500000)⟩, ⟨25, false, (139427/250000)⟩, ⟨68, true, (235317/1000000)⟩, ⟨78, true, (276519/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 82, [34, 32, 13], ⟨238, true, (309593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [6, 34, 36, 13, 4, 1], ⟨357, true, (45667/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [7, 35, 37, 14, 4, 1, 11], ⟨378, true, (255517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [33, 1, 38, 25, 33], ⟨37, false, (13879/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [34, 2, 39, 26, 34], ⟨57, false, (124129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, false⟩, [1, 25, 26, 41, 35, 0], ⟨56, false, (568643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [2, 26, 27, 42, 8, 3], ⟨368, true, (68273/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [36, 0, 39, 41, 11, 10, 8], ⟨56, true, (574459/1000000)⟩⟩]
def state87 : List Endpoint := [⟨56, true, (574459/1000000)⟩, ⟨368, true, (68273/500000)⟩, ⟨56, false, (568643/1000000)⟩, ⟨57, false, (124129/1000000)⟩, ⟨37, false, (13879/25000)⟩, ⟨378, true, (255517/1000000)⟩, ⟨357, true, (45667/200000)⟩, ⟨238, true, (309593/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFQ hBPR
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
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
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  exact false_of_endpoints (index := areaIndex (0,5,6))
    (l := 0) (u := 2) (low := (574459/1000000)) (high := (568643/1000000))
    hstate87 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRmmmpp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAPR
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmppmpp
