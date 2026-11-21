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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpm

/-! The scalar contradiction of the BC/FS route Rpmmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmmm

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

def facts : List SFact := [Bracket.fact (2,7,8) false, Bracket.fact (0,7,8) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,9,4) false, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((237364047467/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((228059846917/3921875000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((9881801766673/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((145410001101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,1,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13193363926231/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((166182851481629/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb13 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht6 (by rfl)
  let tb15 := (Bracket.fact (2,7,8) false) :: (Bracket.fact (0,7,8) false) :: tb13
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyTrace_sound (steps := [(⟨0,2,6,7,8⟩, Bracket.fact (0,7,8) false), (⟨2,0,6,7,8⟩, Bracket.fact (2,7,8) false)]) ht13 (by decide +kernel)
  exact ht15

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5241569629/6300100000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨45, true, (1058530371/6300100000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52504236289/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52504236289/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (5241569629/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((5241569629/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (1058530371/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-1058530371/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [[(-1,[23, 48]), (-1,[24, 38]), (1,[28, 34])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,9⟩
def clause : Clause := [[(-1,[34, 59]), (1,[35, 49]), (-1,[39, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [[(-1,[34, 68]), (1,[36, 48]), (-1,[38, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,4,5,7,8⟩
def clause : Clause := [[(-1,[45, 78]), (-1,[47, 58]), (1,[48, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (-1,[367, 45]), (1,[357, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 3 5 6 8
def clause : Clause := [[(-1,[356, 48]), (1,[568, 34]), (-1,[368, 45]), (-1,[358, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(-1,[567, 48]), (-1,[678, 45]), (1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 5 6 7 9
def clause : Clause := [[(-1,[567, 49]), (-1,[679, 45]), (1,[579, 46]), (-1,[569, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 3 4 5 7
def clause : Clause := [[(-1,[345, 78]), (-1,[457, 38]), (-1,[357, 48]), (1,[347, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(-1,[47, 358]), (1,[478, 35]), (-1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(-1,[46, 378]), (1,[468, 37]), (-1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 1 0 3 4 7
def clause : Clause := [[(1,[34, 157]), (-1,[347, 15]), (-1,[47, 135]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 7 0 3 1 6
def clause : Clause := [[(-1,[13, 567]), (-1,[136, 57]), (1,[16, 357]), (-1,[36, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [[(-1,[34, 567]), (-1,[345, 67]), (-1,[45, 367]), (1,[35, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 0 3 4 8
def clause : Clause := [[(1,[34, 678]), (-1,[348, 67]), (-1,[48, 367]), (-1,[38, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportQuad (0,4,8,3) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 0 8 3 4 6 7
def clause : Clause := [[(1,[346, 78]), (-1,[467, 38]), (-1,[367, 48]), (-1,[347, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(1,[35, 147]), (-1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [[(1,[46]), (-1,[47]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [[(1,[36, 468]), (-1,[46, 368]), (-1,[68, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 5 6 0 4 7 8
def clause : Clause := [[(-1,[47, 568]), (1,[478, 56]), (-1,[78, 456]), (-1,[48, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,4,6,7,8⟩
def clause : Clause := [[(1,[346, 378]), (-1,[347, 368]), (-1,[348, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [[(-1,[36, 467]), (-1,[46, 367]), (1,[67, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(1,[36, 678]), (-1,[67, 368]), (-1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨6,0,4,5,7⟩
def clause : Clause := [[(-1,[46, 567]), (1,[56, 467]), (-1,[67, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨6,3,4,7,8⟩
def clause : Clause := [[(1,[346, 678]), (-1,[367, 468]), (-1,[368, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨7,0,4,5,6⟩
def clause : Clause := [[(-1,[47, 567]), (1,[57, 467]), (-1,[67, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(1,[357, 678]), (-1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨8,3,4,6,7⟩
def clause : Clause := [[(-1,[348, 678]), (-1,[368, 478]), (1,[378, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 6 3 4 5 7
def clause : Clause := [[(-1,[345, 67]), (-1,[457, 36]), (-1,[357, 46]), (1,[347, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 4 0 5 6 7
def clause : Clause := [[(1,[56, 347]), (-1,[567, 34]), (-1,[67, 345]), (-1,[57, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 6 0 4 5 7
def clause : Clause := [[(-1,[45, 367]), (-1,[457, 36]), (1,[57, 346]), (-1,[47, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 8 0 3 5 7
def clause : Clause := [[(1,[35, 478]), (-1,[357, 48]), (-1,[57, 348]), (-1,[37, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 8 0 3 6 7
def clause : Clause := [[(-1,[36, 478]), (-1,[367, 48]), (-1,[67, 348]), (1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 5 6 0 3 4 7
def clause : Clause := [[(-1,[34, 567]), (1,[347, 56]), (-1,[47, 356]), (-1,[37, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (0,4,8,3) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 44, 40], ⟨346, false, (229991/500000)⟩⟩, ⟨.polynomial 1, [6, 33, 18], ⟨46, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [7, 42, 34], ⟨468, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [8, 42, 34], ⟨478, false, (380989/1000000)⟩⟩, ⟨.polynomial 3, [53, 42, 52, 47, 14], ⟨28, true, (5971/62500)⟩⟩, ⟨.polynomial 4, [52, 41, 47, 46, 14], ⟨49, true, (63559/500000)⟩⟩, ⟨.polynomial 5, [53, 38, 49, 46, 11], ⟨36, true, (120173/1000000)⟩⟩, ⟨.polynomial 6, [53, 41, 52, 43, 14], ⟨15, true, (108579/1000000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (108579/1000000)⟩, ⟨36, true, (120173/1000000)⟩, ⟨49, true, (63559/500000)⟩, ⟨28, true, (5971/62500)⟩, ⟨478, false, (380989/1000000)⟩, ⟨468, false, (380989/1000000)⟩, ⟨46, false, (566989/1000000)⟩, ⟨346, false, (229991/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [49, 43, 46, 0, 12], ⟨14, true, (69727/500000)⟩⟩, ⟨.polynomial 8, [50, 40, 48, 46, 14], ⟨57, true, (147969/1000000)⟩⟩, ⟨.polynomial 9, [56, 35, 3, 36, 18], ⟨356, true, (88719/500000)⟩⟩, ⟨.polynomial 10, [39, 34, 38, 36, 10], ⟨138, true, (2681/25000)⟩⟩, ⟨.polynomial 11, [7, 39, 50, 42, 13], ⟨38, true, (55627/500000)⟩⟩, ⟨.polynomial 12, [0, 32, 50, 40, 18], ⟨358, true, (19891/200000)⟩⟩, ⟨.polynomial 13, [3, 53, 29, 61, 38, 55, 12], ⟨357, true, (2664/15625)⟩⟩, ⟨.polynomial 14, [4, 53, 38, 56, 1, 55, 25], ⟨568, true, (200143/1000000)⟩⟩]
def state1 : List Endpoint := [⟨568, true, (200143/1000000)⟩, ⟨357, true, (2664/15625)⟩, ⟨358, true, (19891/200000)⟩, ⟨38, true, (55627/500000)⟩, ⟨138, true, (2681/25000)⟩, ⟨356, true, (88719/500000)⟩, ⟨57, true, (147969/1000000)⟩, ⟨14, true, (69727/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [31, 54, 28, 57, 0, 55, 14], ⟨578, true, (8711/50000)⟩⟩, ⟨.polynomial 16, [32, 11, 28, 58, 31, 56, 15], ⟨579, true, (23543/250000)⟩⟩, ⟨.polynomial 17, [47, 49, 38, 5, 3, 56, 22], ⟨347, true, (37223/200000)⟩⟩, ⟨.polynomial 18, [47, 51, 37, 6, 44, 57, 22], ⟨346, true, (180961/1000000)⟩⟩, ⟨.polynomial 19, [46, 52, 36, 7, 45, 57, 23], ⟨356, true, (180961/1000000)⟩⟩, ⟨.polynomial 20, [17, 30, 60, 7, 52, 50, 59], ⟨357, false, (83639/200000)⟩⟩, ⟨.polynomial 21, [62, 10, 54, 50, 60, 47, 19], ⟨13, true, (354713/1000000)⟩⟩, ⟨.polynomial 22, [63, 45, 55, 4, 61, 47, 20], ⟨37, true, (282941/1000000)⟩⟩]
def state2 : List Endpoint := [⟨37, true, (282941/1000000)⟩, ⟨13, true, (354713/1000000)⟩, ⟨357, false, (83639/200000)⟩, ⟨356, true, (180961/1000000)⟩, ⟨346, true, (180961/1000000)⟩, ⟨347, true, (37223/200000)⟩, ⟨579, true, (23543/250000)⟩, ⟨578, true, (8711/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [5, 16, 63, 50, 0, 45, 34], ⟨157, true, (57593/500000)⟩⟩, ⟨.polynomial 24, [2, 40, 50, 15, 18, 0, 3], ⟨16, true, (18111/125000)⟩⟩, ⟨.polynomial 25, [53, 0, 64, 51, 13, 44, 36], ⟨168, true, (3277/25000)⟩⟩, ⟨.polynomial 26, [74, 42, 56, 60, 68, 51, 36], ⟨467, true, (13071/125000)⟩⟩, ⟨.polynomial 27, [55, 61, 66, 52, 15, 0, 38], ⟨678, true, (50977/500000)⟩⟩, ⟨.polynomial 28, [39, 68, 10], ⟨37, false, (552867/1000000)⟩⟩, ⟨.polynomial 29, [39, 23, 9], ⟨56, false, (575361/1000000)⟩⟩, ⟨.polynomial 30, [24, 5, 56], ⟨13, true, (358061/1000000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (358061/1000000)⟩, ⟨56, false, (575361/1000000)⟩, ⟨37, false, (552867/1000000)⟩, ⟨678, true, (50977/500000)⟩, ⟨467, true, (13071/125000)⟩, ⟨168, true, (3277/25000)⟩, ⟨16, true, (18111/125000)⟩, ⟨157, true, (57593/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [25, 65, 56], ⟨37, true, (306173/1000000)⟩⟩, ⟨.polynomial 32, [72, 66, 5], ⟨46, true, (36321/125000)⟩⟩, ⟨.polynomial 33, [0, 39, 66], ⟨468, false, (369421/1000000)⟩⟩, ⟨.polynomial 34, [25, 68, 50], ⟨56, true, (333969/1000000)⟩⟩, ⟨.polynomial 35, [10, 68, 9], ⟨18, true, (46121/125000)⟩⟩, ⟨.polynomial 36, [70, 69, 8], ⟨78, true, (143977/500000)⟩⟩, ⟨.polynomial 37, [53, 20, 49], ⟨569, true, (70043/250000)⟩⟩, ⟨.polynomial 38, [86, 44], ⟨38, true, (5571/50000)⟩⟩]
def state4 : List Endpoint := [⟨38, true, (5571/50000)⟩, ⟨569, true, (70043/250000)⟩, ⟨78, true, (143977/500000)⟩, ⟨18, true, (46121/125000)⟩, ⟨56, true, (333969/1000000)⟩, ⟨468, false, (369421/1000000)⟩, ⟨46, true, (36321/125000)⟩, ⟨37, true, (306173/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨38, true, (5571/50000)⟩, ⟨569, true, (70043/250000)⟩, ⟨78, true, (143977/500000)⟩, ⟨18, true, (46121/125000)⟩, ⟨56, true, (333969/1000000)⟩, ⟨468, false, (369421/1000000)⟩, ⟨46, true, (36321/125000)⟩, ⟨37, true, (306173/1000000)⟩, ⟨13, true, (358061/1000000)⟩, ⟨56, false, (575361/1000000)⟩, ⟨37, false, (552867/1000000)⟩, ⟨678, true, (50977/500000)⟩, ⟨467, true, (13071/125000)⟩, ⟨356, true, (180961/1000000)⟩, ⟨346, true, (180961/1000000)⟩, ⟨578, true, (8711/50000)⟩, ⟨357, true, (2664/15625)⟩, ⟨358, true, (19891/200000)⟩, ⟨57, true, (147969/1000000)⟩, ⟨14, true, (69727/500000)⟩, ⟨15, true, (108579/1000000)⟩, ⟨36, true, (120173/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5241569629/6300100000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (1058530371/6300100000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 23, 25, 26, 30, 31, 32, 33, 40, 41, 42, 45, 46, 47, 48, 49, 50, 53, 55, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 77, 78, 79, 81, 86, 87, 88, 89] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [1, 9], ⟨59, true, (30649/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [30, 14, 5, 22, 9, 21], ⟨16, true, (75659/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [31, 18, 20, 9, 50, 42, 35], ⟨478, true, (104953/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [31, 41, 1, 24, 32, 23], ⟨56, false, (573621/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [32, 42, 2, 25, 54, 46, 39], ⟨456, true, (64889/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 42, 50, 26, 53, 45, 2], ⟨468, true, (219507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [16, 43, 51, 27, 53, 23, 21], ⟨568, true, (53929/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [32, 1, 51, 13, 59, 7], ⟨36, true, (128709/1000000)⟩⟩]
def state5 : List Endpoint := [⟨36, true, (128709/1000000)⟩, ⟨568, true, (53929/250000)⟩, ⟨468, true, (219507/1000000)⟩, ⟨456, true, (64889/500000)⟩, ⟨56, false, (573621/1000000)⟩, ⟨478, true, (104953/500000)⟩, ⟨16, true, (75659/500000)⟩, ⟨59, true, (30649/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [33, 2, 52, 14, 33], ⟨46, false, (220241/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [34, 3, 53, 15, 28, 12], ⟨16, true, (159603/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [35, 4, 54, 16, 39, 52, 27], ⟨356, false, (376381/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [36, 5, 55, 17, 37, 33], ⟨146, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,5, true⟩, [37, 9, 14, 61, 62, 59], ⟨57, true, (149967/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,5, true⟩, [38, 10, 15, 62, 42, 55, 30], ⟨357, false, (186771/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [10, 46, 59, 1, 66, 56, 28], ⟨347, true, (231019/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [11, 47, 60, 2, 63, 48, 9], ⟨478, true, (27939/125000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (27939/125000)⟩, ⟨347, true, (231019/1000000)⟩, ⟨357, false, (186771/500000)⟩, ⟨57, true, (149967/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨356, false, (376381/1000000)⟩, ⟨16, true, (159603/1000000)⟩, ⟨46, false, (220241/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 40, [8, 6, 54], ⟨13, true, (5958/15625)⟩⟩, ⟨.polynomial 41, [9, 62, 54], ⟨37, true, (314709/1000000)⟩⟩, ⟨.polynomial 2, [43, 67, 2], ⟨78, false, (436477/1000000)⟩⟩, ⟨.polynomial 3, [73, 67, 72, 19, 49], ⟨28, true, (99093/1000000)⟩⟩, ⟨.polynomial 6, [71, 66, 3, 19, 47], ⟨15, true, (66769/500000)⟩⟩, ⟨.polynomial 9, [72, 59, 13, 60, 49], ⟨356, true, (22887/125000)⟩⟩, ⟨.polynomial 42, [61, 58, 39, 60, 11], ⟨138, true, (26531/200000)⟩⟩, ⟨.polynomial 43, [5, 55, 10, 60, 9], ⟨67, true, (115689/1000000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (115689/1000000)⟩, ⟨138, true, (26531/200000)⟩, ⟨356, true, (22887/125000)⟩, ⟨15, true, (66769/500000)⟩, ⟨28, true, (99093/1000000)⟩, ⟨78, false, (436477/1000000)⟩, ⟨37, true, (314709/1000000)⟩, ⟨13, true, (5958/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨67, true, (115689/1000000)⟩, ⟨138, true, (26531/200000)⟩, ⟨356, true, (22887/125000)⟩, ⟨15, true, (66769/500000)⟩, ⟨28, true, (99093/1000000)⟩, ⟨78, false, (436477/1000000)⟩, ⟨347, true, (231019/1000000)⟩, ⟨57, true, (149967/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨46, false, (220241/500000)⟩, ⟨36, true, (128709/1000000)⟩, ⟨568, true, (53929/250000)⟩, ⟨456, true, (64889/500000)⟩, ⟨468, false, (369421/1000000)⟩, ⟨46, true, (36321/125000)⟩, ⟨678, true, (50977/500000)⟩, ⟨467, true, (13071/125000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5241569629/6300100000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (1058530371/6300100000)⟩, ⟨34, true, (347/500)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 9, 11, 12, 15, 16, 17, 19, 29, 30, 35, 36, 47, 48, 49, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 76, 77, 78] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 11, [4, 30, 36, 33, 17], ⟨38, true, (22351/200000)⟩⟩, ⟨.polynomial 12, [0, 25, 36, 31, 20], ⟨358, true, (99517/1000000)⟩⟩, ⟨.polynomial 13, [4, 39, 25, 41, 29, 40, 11], ⟨357, true, (220657/1000000)⟩⟩, ⟨.polynomial 15, [26, 39, 18, 41, 14, 40, 12], ⟨578, true, (230959/1000000)⟩⟩, ⟨.polynomial 44, [20, 3, 31, 40, 10, 38, 9], ⟨346, true, (111933/500000)⟩⟩, ⟨.polynomial 45, [28, 4, 32, 40, 2, 39, 10], ⟨356, true, (218697/1000000)⟩⟩, ⟨.polynomial 21, [20, 7, 40, 37, 42, 34, 19], ⟨13, true, (24323/62500)⟩⟩, ⟨.polynomial 46, [36, 44, 10, 13, 0, 32, 27], ⟨147, true, (122901/1000000)⟩⟩]
def state8 : List Endpoint := [⟨147, true, (122901/1000000)⟩, ⟨13, true, (24323/62500)⟩, ⟨356, true, (218697/1000000)⟩, ⟨346, true, (111933/500000)⟩, ⟨578, true, (230959/1000000)⟩, ⟨357, true, (220657/1000000)⟩, ⟨358, true, (99517/1000000)⟩, ⟨38, true, (22351/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 26, [47, 31, 40, 8, 46, 35, 28], ⟨467, true, (21553/200000)⟩⟩, ⟨.polynomial 27, [39, 9, 45, 36, 8, 0, 30], ⟨678, true, (104983/1000000)⟩⟩, ⟨.polynomial 29, [30, 20, 4], ⟨56, false, (529089/1000000)⟩⟩, ⟨.polynomial 31, [21, 11, 38], ⟨37, true, (168699/500000)⟩⟩, ⟨.polynomial 32, [49, 12, 3], ⟨46, true, (158227/500000)⟩⟩, ⟨.polynomial 33, [0, 32, 47], ⟨468, false, (68707/200000)⟩⟩, ⟨.polynomial 34, [21, 14, 37], ⟨56, true, (5604/15625)⟩⟩, ⟨.polynomial 36, [15, 49, 5], ⟨78, true, (39209/125000)⟩⟩]
def state9 : List Endpoint := [⟨78, true, (39209/125000)⟩, ⟨56, true, (5604/15625)⟩, ⟨468, false, (68707/200000)⟩, ⟨46, true, (158227/500000)⟩, ⟨37, true, (168699/500000)⟩, ⟨56, false, (529089/1000000)⟩, ⟨678, true, (104983/1000000)⟩, ⟨467, true, (21553/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [36, 10, 1, 26, 52, 46, 40], ⟨468, true, (242957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [37, 14, 24, 5, 53, 47, 41], ⟨478, true, (244301/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [37, 1, 52, 5, 37], ⟨46, false, (52129/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [38, 2, 53, 6, 39, 51, 17], ⟨356, false, (85701/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,5, true⟩, [39, 2, 4, 57, 58, 55], ⟨57, true, (31141/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [40, 3, 5, 58, 40], ⟨78, false, (51961/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [41, 4, 6, 59, 41], ⟨478, false, (346317/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [12, 46, 23, 2, 62, 55, 18], ⟨347, true, (126659/500000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (126659/500000)⟩, ⟨478, false, (346317/1000000)⟩, ⟨78, false, (51961/125000)⟩, ⟨57, true, (31141/200000)⟩, ⟨356, false, (85701/250000)⟩, ⟨46, false, (52129/125000)⟩, ⟨478, true, (244301/1000000)⟩, ⟨468, true, (242957/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [32, 46, 15, 16, 54, 25, 50], ⟨378, true, (49737/500000)⟩⟩, ⟨.polynomial 47, [46, 62, 1], ⟨37, false, (15177/31250)⟩⟩, ⟨.polynomial 48, [7, 63, 17], ⟨67, false, (216267/1000000)⟩⟩, ⟨.polynomial 49, [6, 27, 50], ⟨56, true, (182197/500000)⟩⟩, ⟨.polynomial 50, [7, 12, 24], ⟨58, true, (43771/62500)⟩⟩, ⟨.polynomial 3, [70, 65, 69, 28, 50], ⟨28, true, (49579/500000)⟩⟩, ⟨.polynomial 8, [68, 14, 67, 1, 49], ⟨57, true, (19561/125000)⟩⟩, ⟨.polynomial 51, [18, 57, 65, 26, 17], ⟨36, true, (4571/31250)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (4571/31250)⟩, ⟨57, true, (19561/125000)⟩, ⟨28, true, (49579/500000)⟩, ⟨58, true, (43771/62500)⟩, ⟨56, true, (182197/500000)⟩, ⟨67, false, (216267/1000000)⟩, ⟨37, false, (15177/31250)⟩, ⟨378, true, (49737/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨36, true, (4571/31250)⟩, ⟨57, true, (19561/125000)⟩, ⟨28, true, (49579/500000)⟩, ⟨58, true, (43771/62500)⟩, ⟨56, true, (182197/500000)⟩, ⟨67, false, (216267/1000000)⟩, ⟨37, false, (15177/31250)⟩, ⟨378, true, (49737/500000)⟩, ⟨347, true, (126659/500000)⟩, ⟨478, false, (346317/1000000)⟩, ⟨78, false, (51961/125000)⟩, ⟨356, false, (85701/250000)⟩, ⟨46, false, (52129/125000)⟩, ⟨78, true, (39209/125000)⟩, ⟨46, true, (158227/500000)⟩, ⟨467, true, (21553/200000)⟩, ⟨456, true, (64889/500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5241569629/6300100000)⟩, ⟨567, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (1058530371/6300100000)⟩, ⟨34, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 19, 23, 44, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 62, 64, 65, 66, 68, 69, 70, 71, 73] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 52, [0, 22, 4, 26, 11], ⟨67, true, (138539/1000000)⟩⟩, ⟨.polynomial 52, [1, 23, 5, 27, 6], ⟨356, true, (109799/500000)⟩⟩, ⟨.polynomial 11, [4, 29, 33, 31, 19], ⟨38, true, (27941/250000)⟩⟩, ⟨.polynomial 12, [0, 26, 6, 30, 22], ⟨358, true, (1003/10000)⟩⟩, ⟨.polynomial 13, [2, 36, 26, 38, 30, 37, 16], ⟨357, true, (48241/200000)⟩⟩, ⟨.polynomial 44, [20, 2, 31, 36, 13, 35, 15], ⟨346, true, (240913/1000000)⟩⟩, ⟨.polynomial 45, [28, 3, 32, 9, 1, 36, 16], ⟨356, true, (235651/1000000)⟩⟩, ⟨.polynomial 22, [21, 14, 37, 15, 38, 33, 13], ⟨468, true, (123109/500000)⟩⟩]
def state12 : List Endpoint := [⟨468, true, (123109/500000)⟩, ⟨356, true, (235651/1000000)⟩, ⟨346, true, (240913/1000000)⟩, ⟨357, true, (48241/200000)⟩, ⟨358, true, (1003/10000)⟩, ⟨38, true, (27941/250000)⟩, ⟨356, true, (109799/500000)⟩, ⟨67, true, (138539/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 53, [12, 15, 38, 3, 11, 34, 14], ⟨568, true, (254931/1000000)⟩⟩, ⟨.polynomial 54, [41, 0, 22, 25, 40, 31, 18], ⟨56, true, (37237/100000)⟩⟩, ⟨.polynomial 26, [44, 32, 38, 9, 43, 36, 30], ⟨467, true, (22197/200000)⟩⟩, ⟨.polynomial 27, [38, 10, 42, 37, 8, 0, 32], ⟨678, true, (107971/1000000)⟩⟩, ⟨.polynomial 55, [12, 26, 6], ⟨34, true, (703639/1000000)⟩⟩, ⟨.polynomial 29, [13, 3, 6], ⟨35, true, (754293/1000000)⟩⟩, ⟨.polynomial 29, [34, 14, 7], ⟨56, false, (123643/250000)⟩⟩, ⟨.polynomial 31, [15, 14, 41], ⟨37, true, (377811/1000000)⟩⟩]
def state13 : List Endpoint := [⟨37, true, (377811/1000000)⟩, ⟨56, false, (123643/250000)⟩, ⟨35, true, (754293/1000000)⟩, ⟨34, true, (703639/1000000)⟩, ⟨678, true, (107971/1000000)⟩, ⟨467, true, (22197/200000)⟩, ⟨56, true, (37237/100000)⟩, ⟨568, true, (254931/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [48, 15, 5], ⟨46, true, (85631/250000)⟩⟩, ⟨.polynomial 33, [36, 47, 9], ⟨46, false, (413771/1000000)⟩⟩, ⟨.polynomial 33, [1, 37, 48], ⟨468, false, (63493/200000)⟩⟩, ⟨.polynomial 34, [20, 18, 41], ⟨56, true, (388027/1000000)⟩⟩, ⟨.polynomial 56, [0, 50, 11], ⟨58, true, (367979/500000)⟩⟩, ⟨.polynomial 36, [20, 51, 9], ⟨78, true, (33951/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [43, 30, 54, 6, 8, 55], ⟨57, true, (80307/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [43, 18, 0, 7, 43], ⟨37, false, (118669/250000)⟩⟩]
def state14 : List Endpoint := [⟨37, false, (118669/250000)⟩, ⟨57, true, (80307/500000)⟩, ⟨78, true, (33951/100000)⟩, ⟨58, true, (367979/500000)⟩, ⟨56, true, (388027/1000000)⟩, ⟨468, false, (63493/200000)⟩, ⟨46, false, (413771/1000000)⟩, ⟨46, true, (85631/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [44, 19, 1, 8, 55, 51, 47], ⟨478, true, (25839/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [1, 51, 24, 25, 56, 52, 0], ⟨468, true, (130857/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 6,8, true⟩, [8, 15, 25, 58, 56, 7], ⟨678, false, (136013/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [46, 1, 57, 10, 46], ⟨46, false, (15931/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [47, 2, 58, 11, 49, 55], ⟨346, false, (19279/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [48, 3, 59, 12, 49, 57, 25], ⟨356, false, (19291/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,5, true⟩, [49, 5, 8, 62, 63, 9], ⟨57, true, (166653/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [50, 6, 9, 63, 50], ⟨78, false, (401599/1000000)⟩⟩]
def state15 : List Endpoint := [⟨78, false, (401599/1000000)⟩, ⟨57, true, (166653/1000000)⟩, ⟨356, false, (19291/62500)⟩, ⟨346, false, (19279/62500)⟩, ⟨46, false, (15931/40000)⟩, ⟨678, false, (136013/1000000)⟩, ⟨468, true, (130857/500000)⟩, ⟨478, true, (25839/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 3,4, true⟩, [51, 7, 10, 64, 53, 59], ⟨347, false, (342613/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,5, true⟩, [52, 8, 11, 65, 53, 61, 29], ⟨357, false, (304969/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [53, 9, 12, 66, 53], ⟨478, false, (320479/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [20, 57, 34, 4, 22, 63, 29], ⟨347, true, (68039/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [21, 58, 35, 5, 67, 59, 10], ⟨478, true, (262863/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,7, true⟩, [5, 25, 67, 36, 69, 2], ⟨467, false, (1351/10000)⟩⟩, ⟨.polynomial 47, [22, 70, 2], ⟨34, true, (742967/1000000)⟩⟩, ⟨.polynomial 48, [11, 71, 28], ⟨67, false, (19429/100000)⟩⟩]
def state16 : List Endpoint := [⟨67, false, (19429/100000)⟩, ⟨34, true, (742967/1000000)⟩, ⟨467, false, (1351/10000)⟩, ⟨478, true, (262863/1000000)⟩, ⟨347, true, (68039/250000)⟩, ⟨478, false, (320479/1000000)⟩, ⟨357, false, (304969/1000000)⟩, ⟨347, false, (342613/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨67, false, (19429/100000)⟩, ⟨34, true, (742967/1000000)⟩, ⟨467, false, (1351/10000)⟩, ⟨478, true, (262863/1000000)⟩, ⟨347, true, (68039/250000)⟩, ⟨357, false, (304969/1000000)⟩, ⟨347, false, (342613/1000000)⟩, ⟨57, true, (166653/1000000)⟩, ⟨356, false, (19291/62500)⟩, ⟨346, false, (19279/62500)⟩, ⟨46, false, (15931/40000)⟩, ⟨678, false, (136013/1000000)⟩, ⟨468, true, (130857/500000)⟩, ⟨78, true, (33951/100000)⟩, ⟨468, false, (63493/200000)⟩, ⟨46, true, (85631/250000)⟩, ⟨467, true, (22197/200000)⟩, ⟨67, true, (138539/1000000)⟩, ⟨36, true, (4571/31250)⟩, ⟨456, true, (64889/500000)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (1058530371/6300100000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 18, 21, 23, 29, 39, 40, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 1, [15, 31, 12], ⟨48, true, (348619/500000)⟩⟩, ⟨.polynomial 2, [22, 33, 4], ⟨78, false, (198563/500000)⟩⟩, ⟨.polynomial 49, [9, 19, 25], ⟨56, true, (24887/62500)⟩⟩, ⟨.polynomial 57, [37, 31, 4, 33, 23], ⟨38, true, (117797/1000000)⟩⟩, ⟨.polynomial 58, [8, 30, 32, 31, 13], ⟨378, true, (27523/250000)⟩⟩, ⟨.polynomial 59, [23, 21, 20, 32, 5], ⟨346, true, (24751/100000)⟩⟩, ⟨.polynomial 51, [21, 32, 37, 0, 20], ⟨36, true, (172847/1000000)⟩⟩, ⟨.polynomial 52, [0, 30, 4, 34, 15], ⟨67, true, (172057/1000000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (172057/1000000)⟩, ⟨36, true, (172847/1000000)⟩, ⟨346, true, (24751/100000)⟩, ⟨378, true, (27523/250000)⟩, ⟨38, true, (117797/1000000)⟩, ⟨56, true, (24887/62500)⟩, ⟨78, false, (198563/500000)⟩, ⟨48, true, (348619/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [1, 31, 5, 35, 8], ⟨356, true, (34167/125000)⟩⟩, ⟨.polynomial 52, [9, 17, 2, 32, 36], ⟨56, false, (471979/1000000)⟩⟩, ⟨.polynomial 60, [2, 36, 41, 37, 21], ⟨36, true, (90617/500000)⟩⟩, ⟨.polynomial 61, [26, 34, 3, 30, 1], ⟨467, true, (114801/1000000)⟩⟩, ⟨.polynomial 62, [39, 24, 38, 0, 21], ⟨678, true, (28379/250000)⟩⟩, ⟨.polynomial 63, [45, 36, 5, 38, 15], ⟨57, true, (182459/1000000)⟩⟩, ⟨.polynomial 64, [0, 1, 27, 37, 14], ⟨578, true, (53823/200000)⟩⟩, ⟨.polynomial 65, [42, 0, 10, 38, 20], ⟨678, true, (57819/500000)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (57819/500000)⟩, ⟨578, true, (53823/200000)⟩, ⟨57, true, (182459/1000000)⟩, ⟨678, true, (28379/250000)⟩, ⟨467, true, (114801/1000000)⟩, ⟨36, true, (90617/500000)⟩, ⟨56, false, (471979/1000000)⟩, ⟨356, true, (34167/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 66, [44, 0, 42, 19, 30], ⟨378, true, (693/6250)⟩⟩, ⟨.polynomial 13, [8, 49, 40, 18, 44, 50, 27], ⟨357, true, (276547/1000000)⟩⟩, ⟨.polynomial 13, [9, 50, 41, 19, 45, 51, 23], ⟨46, true, (361157/1000000)⟩⟩, ⟨.polynomial 67, [48, 11, 44, 8, 1, 0, 9], ⟨347, true, (292347/1000000)⟩⟩, ⟨.polynomial 44, [8, 16, 47, 19, 0, 51, 18], ⟨346, true, (66449/250000)⟩⟩, ⟨.polynomial 68, [44, 22, 13, 50, 7, 0, 11], ⟨347, true, (294171/1000000)⟩⟩, ⟨.polynomial 69, [55, 49, 47, 11, 54, 13, 31], ⟨57, true, (93853/500000)⟩⟩, ⟨.polynomial 22, [4, 6, 54, 1, 22, 50, 37], ⟨37, true, (416569/1000000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (416569/1000000)⟩, ⟨57, true, (93853/500000)⟩, ⟨347, true, (294171/1000000)⟩, ⟨346, true, (66449/250000)⟩, ⟨347, true, (292347/1000000)⟩, ⟨46, true, (361157/1000000)⟩, ⟨357, true, (276547/1000000)⟩, ⟨378, true, (693/6250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨37, true, (416569/1000000)⟩, ⟨57, true, (93853/500000)⟩, ⟨357, true, (276547/1000000)⟩, ⟨36, true, (90617/500000)⟩, ⟨356, true, (34167/125000)⟩, ⟨67, true, (172057/1000000)⟩, ⟨48, true, (348619/500000)⟩, ⟨34, true, (742967/1000000)⟩, ⟨347, false, (342613/1000000)⟩, ⟨468, false, (63493/200000)⟩, ⟨456, true, (64889/500000)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 6, 13, 15, 16, 23, 25, 30, 38, 43, 46, 47, 48, 51, 52, 56] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 70, [2, 6, 1, 15, 0, 13, 11], ⟨478, true, (56821/200000)⟩⟩, ⟨.polynomial 71, [4, 0, 15, 7, 6, 16, 10], ⟨37, true, (83369/200000)⟩⟩, ⟨.polynomial 72, [9, 14, 18, 6, 0, 12, 10], ⟨56, true, (108441/250000)⟩⟩, ⟨.polynomial 29, [6, 0, 7], ⟨35, true, (444167/500000)⟩⟩]
def state20 : List Endpoint := [⟨35, true, (444167/500000)⟩, ⟨56, true, (108441/250000)⟩, ⟨37, true, (83369/200000)⟩, ⟨478, true, (56821/200000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  exact false_of_endpoints (index := areaIndex (0,3,5))
    (l := 0) (u := 15) (low := (444167/500000)) (high := (220/251))
    hstate20 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmmm
