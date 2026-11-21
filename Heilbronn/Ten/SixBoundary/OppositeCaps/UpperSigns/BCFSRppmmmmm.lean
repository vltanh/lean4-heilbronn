module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmm

/-! The scalar contradiction of the BC/FS route Rppmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmmm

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,7,8) false, Bracket.fact (0,7,8) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (7,9,4) false, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((342583278581/6902500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4606319700791/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((8181201766673/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((142564611/196093750000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  let tb11 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb4
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht4 (by rfl)
  let tb13 := (Bracket.fact (2,7,8) false) :: (Bracket.fact (0,7,8) false) :: tb11
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyTrace_sound (steps := [(⟨0,2,6,7,8⟩, Bracket.fact (0,7,8) false), (⟨2,0,6,7,8⟩, Bracket.fact (2,7,8) false)]) ht11 (by decide +kernel)
  exact ht13

def seeds : List Endpoint := [⟨458, false, (97076711/251000000)⟩, ⟨137, false, (1534490538149/2510000000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (97076711/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((97076711/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (1534490538149/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((1534490538149/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (549118407/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-549118407/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [[(-1,[23, 48]), (-1,[24, 38]), (1,[28, 34])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [[(-1,[34, 68]), (1,[36, 48]), (-1,[38, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,7,8⟩
def clause : Clause := [[(-1,[45, 78]), (-1,[47, 58]), (1,[48, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (-1,[367, 45]), (1,[357, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 4 3 5 6 8
def clause : Clause := [[(-1,[356, 48]), (1,[568, 34]), (-1,[368, 45]), (-1,[358, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(-1,[567, 48]), (-1,[678, 45]), (1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 8 3 4 5 7
def clause : Clause := [[(-1,[345, 78]), (-1,[457, 38]), (-1,[357, 48]), (1,[347, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 3 4 6 7
def clause : Clause := [[(1,[346, 78]), (-1,[467, 38]), (-1,[367, 48]), (-1,[347, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [[(-1,[34, 567]), (-1,[345, 67]), (-1,[45, 367]), (1,[35, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 7 0 3 4 8
def clause : Clause := [[(1,[34, 678]), (-1,[348, 67]), (-1,[48, 367]), (-1,[38, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.supportQuad (0,4,8,3) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [[(1,[36, 468]), (-1,[46, 368]), (-1,[68, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 6 0 3 4 8
def clause : Clause := [[(1,[34, 568]), (-1,[348, 56]), (-1,[48, 356]), (-1,[38, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [[(1,[46]), (-1,[47]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(1,[36, 678]), (-1,[67, 368]), (-1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 6 0 4 5 7
def clause : Clause := [[(-1,[45, 367]), (-1,[457, 36]), (1,[57, 346]), (-1,[47, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (0,4,8,3) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 24, 11], ⟨46, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [6, 29, 11], ⟨78, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [36, 29, 35, 33, 9], ⟨28, true, (24053/250000)⟩⟩, ⟨.polynomial 3, [35, 27, 34, 32, 8], ⟨36, true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [34, 27, 32, 30, 9], ⟨57, true, (72623/500000)⟩⟩, ⟨.polynomial 5, [24, 21, 23, 22, 6], ⟨356, true, (2993/25000)⟩⟩, ⟨.polynomial 6, [3, 26, 33, 28, 8], ⟨38, true, (111349/1000000)⟩⟩, ⟨.polynomial 7, [0, 20, 33, 27, 12], ⟨358, true, (49733/500000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (49733/500000)⟩, ⟨38, true, (111349/1000000)⟩, ⟨356, true, (2993/25000)⟩, ⟨57, true, (72623/500000)⟩, ⟨36, true, (120173/1000000)⟩, ⟨28, true, (24053/250000)⟩, ⟨78, false, (566989/1000000)⟩, ⟨46, false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [2, 36, 17, 40, 24, 38, 7], ⟨357, true, (159823/1000000)⟩⟩, ⟨.polynomial 9, [3, 36, 24, 39, 1, 38, 16], ⟨568, true, (4683/31250)⟩⟩, ⟨.polynomial 10, [19, 37, 18, 40, 0, 38, 9], ⟨578, true, (82383/500000)⟩⟩, ⟨.polynomial 11, [32, 34, 25, 4, 2, 38, 15], ⟨347, true, (88837/500000)⟩⟩, ⟨.polynomial 12, [24, 5, 28, 39, 0, 36, 10], ⟨346, true, (161239/1000000)⟩⟩, ⟨.polynomial 13, [45, 22, 34, 38, 43, 29, 19], ⟨467, true, (25947/250000)⟩⟩, ⟨.polynomial 14, [34, 39, 41, 30, 7, 0, 21], ⟨678, true, (10097/100000)⟩⟩, ⟨.polynomial 15, [22, 43, 3], ⟨37, false, (35541/62500)⟩⟩]
def state1 : List Endpoint := [⟨37, false, (35541/62500)⟩, ⟨678, true, (10097/100000)⟩, ⟨467, true, (25947/250000)⟩, ⟨346, true, (161239/1000000)⟩, ⟨347, true, (88837/500000)⟩, ⟨578, true, (82383/500000)⟩, ⟨568, true, (4683/31250)⟩, ⟨357, true, (159823/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 41, 32], ⟨37, true, (306173/1000000)⟩⟩, ⟨.polynomial 17, [44, 21, 17], ⟨45, false, (284627/500000)⟩⟩, ⟨.polynomial 18, [46, 43, 4], ⟨46, true, (72447/250000)⟩⟩, ⟨.polynomial 19, [44, 43, 4], ⟨78, true, (28697/100000)⟩⟩, ⟨.polynomial 20, [52, 25], ⟨38, true, (5571/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [27, 12, 16, 4, 48, 41, 34], ⟨478, true, (50647/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [6, 38, 47, 18, 49, 42, 0], ⟨468, true, (13403/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [7, 39, 48, 19, 49, 15, 12], ⟨568, true, (210497/1000000)⟩⟩]
def state2 : List Endpoint := [⟨568, true, (210497/1000000)⟩, ⟨468, true, (13403/62500)⟩, ⟨478, true, (50647/250000)⟩, ⟨38, true, (5571/50000)⟩, ⟨78, true, (28697/100000)⟩, ⟨46, true, (72447/250000)⟩, ⟨45, false, (284627/500000)⟩, ⟨37, true, (306173/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [29, 1, 48, 5, 56, 3], ⟨36, true, (64297/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [30, 2, 49, 6, 30], ⟨46, false, (445541/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, false⟩, [31, 3, 50, 7, 8, 30], ⟨56, false, (294463/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,5, true⟩, [32, 5, 7, 55, 57, 53], ⟨57, true, (146947/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,5, true⟩, [33, 6, 8, 56, 34, 49, 20], ⟨357, false, (374847/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [2, 38, 54, 1, 61, 50, 16], ⟨347, true, (22301/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 39, 55, 2, 57, 43, 7], ⟨478, true, (218209/1000000)⟩⟩, ⟨.polynomial 21, [6, 56, 47], ⟨37, true, (157297/500000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (157297/500000)⟩, ⟨478, true, (218209/1000000)⟩, ⟨347, true, (22301/100000)⟩, ⟨357, false, (374847/1000000)⟩, ⟨57, true, (146947/1000000)⟩, ⟨56, false, (294463/500000)⟩, ⟨46, false, (445541/1000000)⟩, ⟨36, true, (64297/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨37, true, (157297/500000)⟩, ⟨478, true, (218209/1000000)⟩, ⟨347, true, (22301/100000)⟩, ⟨357, false, (374847/1000000)⟩, ⟨57, true, (146947/1000000)⟩, ⟨46, false, (445541/1000000)⟩, ⟨36, true, (64297/500000)⟩, ⟨568, true, (210497/1000000)⟩, ⟨38, true, (5571/50000)⟩, ⟨678, true, (10097/100000)⟩, ⟨467, true, (25947/250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨567, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 8, 11, 17, 18, 34, 35, 36, 37, 38, 39, 41, 45, 46, 47, 48, 52, 53, 54, 56, 57, 58, 59, 60, 62, 64, 65, 66] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 1, [14, 29, 1], ⟨78, false, (22089/50000)⟩⟩, ⟨.polynomial 22, [5, 27, 18], ⟨56, true, (332947/1000000)⟩⟩, ⟨.polynomial 23, [1, 27, 11], ⟨67, false, (24781/100000)⟩⟩, ⟨.polynomial 2, [36, 31, 35, 11, 19], ⟨28, true, (100037/1000000)⟩⟩, ⟨.polynomial 24, [10, 21, 2, 25, 1], ⟨356, true, (17321/100000)⟩⟩, ⟨.polynomial 25, [5, 22, 9, 26, 8], ⟨67, true, (28627/250000)⟩⟩, ⟨.polynomial 6, [2, 28, 34, 30, 17], ⟨38, true, (6993/62500)⟩⟩, ⟨.polynomial 7, [0, 25, 34, 29, 21], ⟨358, true, (99533/1000000)⟩⟩]
def state4 : List Endpoint := [⟨358, true, (99533/1000000)⟩, ⟨38, true, (6993/62500)⟩, ⟨67, true, (28627/250000)⟩, ⟨356, true, (17321/100000)⟩, ⟨28, true, (100037/1000000)⟩, ⟨67, false, (24781/100000)⟩, ⟨56, true, (332947/1000000)⟩, ⟨78, false, (22089/50000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 8, [3, 37, 25, 39, 29, 38, 13], ⟨357, true, (107277/500000)⟩⟩, ⟨.polynomial 10, [26, 37, 18, 39, 16, 38, 14], ⟨578, true, (225211/1000000)⟩⟩, ⟨.polynomial 12, [20, 3, 31, 38, 12, 35, 9], ⟨346, true, (219327/1000000)⟩⟩, ⟨.polynomial 26, [28, 4, 32, 38, 2, 36, 10], ⟨356, true, (42963/200000)⟩⟩, ⟨.polynomial 13, [43, 29, 35, 6, 42, 33, 27], ⟨467, true, (106819/1000000)⟩⟩, ⟨.polynomial 14, [35, 7, 41, 34, 6, 0, 29], ⟨678, true, (6489/62500)⟩⟩, ⟨.polynomial 27, [29, 20, 2], ⟨56, false, (266543/500000)⟩⟩, ⟨.polynomial 28, [30, 19, 6], ⟨37, false, (257497/500000)⟩⟩]
def state5 : List Endpoint := [⟨37, false, (257497/500000)⟩, ⟨56, false, (266543/500000)⟩, ⟨678, true, (6489/62500)⟩, ⟨467, true, (106819/1000000)⟩, ⟨356, true, (42963/200000)⟩, ⟨346, true, (219327/1000000)⟩, ⟨578, true, (225211/1000000)⟩, ⟨357, true, (107277/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 16, [22, 10, 37], ⟨37, true, (168051/500000)⟩⟩, ⟨.polynomial 18, [46, 11, 4], ⟨46, true, (314327/1000000)⟩⟩, ⟨.polynomial 29, [0, 32, 43], ⟨468, false, (172831/500000)⟩⟩, ⟨.polynomial 30, [23, 13, 36], ⟨56, true, (70891/200000)⟩⟩, ⟨.polynomial 19, [14, 45, 6], ⟨78, true, (77833/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [36, 9, 1, 27, 49, 43, 39], ⟨468, true, (48059/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [37, 13, 26, 5, 50, 44, 40], ⟨478, true, (60029/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [7, 44, 17, 29, 53, 46, 42], ⟨456, true, (112003/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (112003/1000000)⟩, ⟨478, true, (60029/250000)⟩, ⟨468, true, (48059/200000)⟩, ⟨78, true, (77833/250000)⟩, ⟨56, true, (70891/200000)⟩, ⟨468, false, (172831/500000)⟩, ⟨46, true, (314327/1000000)⟩, ⟨37, true, (168051/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [8, 45, 18, 30, 51, 16, 14], ⟨568, true, (119133/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [39, 3, 50, 7, 39], ⟨46, false, (209847/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [40, 4, 51, 8, 41, 49, 18], ⟨356, false, (172777/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,5, true⟩, [41, 4, 6, 56, 57, 54], ⟨57, true, (30429/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [42, 5, 7, 57, 42], ⟨78, false, (419873/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [14, 46, 23, 1, 60, 52, 18], ⟨347, true, (250379/1000000)⟩⟩, ⟨.polynomial 22, [2, 24, 47], ⟨56, true, (359653/1000000)⟩⟩, ⟨.polynomial 2, [64, 59, 63, 24, 47], ⟨28, true, (20027/200000)⟩⟩]
def state7 : List Endpoint := [⟨28, true, (20027/200000)⟩, ⟨56, true, (359653/1000000)⟩, ⟨347, true, (250379/1000000)⟩, ⟨78, false, (419873/1000000)⟩, ⟨57, true, (30429/200000)⟩, ⟨356, false, (172777/500000)⟩, ⟨46, false, (209847/500000)⟩, ⟨568, true, (119133/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 31, [14, 52, 57, 21, 13], ⟨36, true, (143579/1000000)⟩⟩, ⟨.polynomial 24, [0, 50, 2, 54, 6], ⟨67, true, (33859/250000)⟩⟩, ⟨.polynomial 6, [2, 56, 62, 58, 45], ⟨38, true, (55951/500000)⟩⟩, ⟨.polynomial 7, [0, 53, 62, 57, 49], ⟨358, true, (19907/200000)⟩⟩, ⟨.polynomial 8, [24, 65, 53, 67, 57, 66, 10], ⟨357, true, (236987/1000000)⟩⟩, ⟨.polynomial 10, [54, 65, 23, 67, 12, 66, 11], ⟨578, true, (246327/1000000)⟩⟩, ⟨.polynomial 12, [25, 3, 59, 66, 8, 63, 9], ⟨346, true, (59411/250000)⟩⟩, ⟨.polynomial 26, [56, 4, 60, 66, 2, 64, 10], ⟨356, true, (46199/200000)⟩⟩]
def state8 : List Endpoint := [⟨356, true, (46199/200000)⟩, ⟨346, true, (59411/250000)⟩, ⟨578, true, (246327/1000000)⟩, ⟨357, true, (236987/1000000)⟩, ⟨358, true, (19907/200000)⟩, ⟨38, true, (55951/500000)⟩, ⟨67, true, (33859/250000)⟩, ⟨36, true, (143579/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨356, true, (46199/200000)⟩, ⟨346, true, (59411/250000)⟩, ⟨578, true, (246327/1000000)⟩, ⟨357, true, (236987/1000000)⟩, ⟨358, true, (19907/200000)⟩, ⟨38, true, (55951/500000)⟩, ⟨67, true, (33859/250000)⟩, ⟨36, true, (143579/1000000)⟩, ⟨56, true, (359653/1000000)⟩, ⟨347, true, (250379/1000000)⟩, ⟨57, true, (30429/200000)⟩, ⟨456, true, (112003/1000000)⟩, ⟨46, true, (314327/1000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨567, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 16, 22, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 73] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 32, [23, 8, 27, 0, 5, 11, 17], ⟨568, true, (245781/1000000)⟩⟩, ⟨.polynomial 13, [31, 19, 25, 7, 30, 23, 17], ⟨467, true, (13721/125000)⟩⟩, ⟨.polynomial 14, [25, 8, 29, 24, 7, 0, 19], ⟨678, true, (53269/500000)⟩⟩, ⟨.polynomial 33, [10, 15, 4], ⟨34, true, (13911/20000)⟩⟩, ⟨.polynomial 27, [11, 12, 4], ⟨35, true, (734227/1000000)⟩⟩, ⟨.polynomial 27, [21, 12, 5], ⟨56, false, (501921/1000000)⟩⟩, ⟨.polynomial 16, [13, 12, 28], ⟨37, true, (74403/200000)⟩⟩, ⟨.polynomial 18, [35, 13, 5], ⟨46, true, (84551/250000)⟩⟩]
def state9 : List Endpoint := [⟨46, true, (84551/250000)⟩, ⟨37, true, (74403/200000)⟩, ⟨56, false, (501921/1000000)⟩, ⟨35, true, (734227/1000000)⟩, ⟨34, true, (13911/20000)⟩, ⟨678, true, (53269/500000)⟩, ⟨467, true, (13721/125000)⟩, ⟨568, true, (245781/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 29, [0, 23, 34], ⟨468, false, (64357/200000)⟩⟩, ⟨.polynomial 30, [19, 15, 27], ⟨56, true, (380581/1000000)⟩⟩, ⟨.polynomial 34, [0, 36, 9], ⟨58, true, (359681/500000)⟩⟩, ⟨.polynomial 19, [17, 37, 8], ⟨78, true, (167487/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [29, 21, 40, 5, 7, 41], ⟨57, true, (19071/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [29, 16, 0, 6, 29], ⟨37, false, (24347/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [30, 17, 1, 7, 41, 37, 33], ⟨478, true, (127749/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [1, 37, 21, 22, 42, 38, 0], ⟨468, true, (127849/500000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (127849/500000)⟩, ⟨478, true, (127749/500000)⟩, ⟨37, false, (24347/50000)⟩, ⟨57, true, (19071/125000)⟩, ⟨78, true, (167487/500000)⟩, ⟨58, true, (359681/500000)⟩, ⟨56, true, (380581/1000000)⟩, ⟨468, false, (64357/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [2, 38, 22, 23, 5, 20, 18], ⟨568, true, (261197/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,4, false⟩, [32, 1, 43, 9, 32], ⟨46, false, (404291/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [33, 2, 44, 10, 35, 41], ⟨346, false, (316911/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [34, 3, 45, 11, 35, 43, 23], ⟨356, false, (78651/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,5, true⟩, [35, 5, 8, 48, 49, 9], ⟨57, true, (80161/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 6,8, true⟩, [36, 6, 9, 49, 47, 12], ⟨678, false, (141301/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [16, 40, 28, 1, 18, 46, 23], ⟨347, true, (66489/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [17, 41, 29, 2, 50, 42, 7], ⟨478, true, (128163/500000)⟩⟩]
def state11 : List Endpoint := [⟨478, true, (128163/500000)⟩, ⟨347, true, (66489/250000)⟩, ⟨678, false, (141301/1000000)⟩, ⟨57, true, (80161/500000)⟩, ⟨356, false, (78651/250000)⟩, ⟨346, false, (316911/1000000)⟩, ⟨46, false, (404291/1000000)⟩, ⟨568, true, (261197/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 35, [17, 52, 1], ⟨34, true, (730971/1000000)⟩⟩, ⟨.polynomial 36, [7, 53, 23], ⟨67, false, (201523/1000000)⟩⟩, ⟨.polynomial 1, [41, 54, 2], ⟨78, false, (403663/1000000)⟩⟩, ⟨.polynomial 22, [6, 33, 45], ⟨56, true, (194379/500000)⟩⟩, ⟨.polynomial 37, [0, 54, 11], ⟨58, true, (148591/200000)⟩⟩, ⟨.polynomial 38, [60, 52, 4, 54, 42], ⟨38, true, (58053/500000)⟩⟩, ⟨.polynomial 31, [22, 51, 56, 31, 21], ⟨36, true, (166427/1000000)⟩⟩, ⟨.polynomial 24, [0, 49, 3, 53, 11], ⟨67, true, (82059/500000)⟩⟩]
def state12 : List Endpoint := [⟨67, true, (82059/500000)⟩, ⟨36, true, (166427/1000000)⟩, ⟨38, true, (58053/500000)⟩, ⟨58, true, (148591/200000)⟩, ⟨56, true, (194379/500000)⟩, ⟨78, false, (403663/1000000)⟩, ⟨67, false, (201523/1000000)⟩, ⟨34, true, (730971/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨67, true, (82059/500000)⟩, ⟨36, true, (166427/1000000)⟩, ⟨38, true, (58053/500000)⟩, ⟨58, true, (148591/200000)⟩, ⟨56, true, (194379/500000)⟩, ⟨78, false, (403663/1000000)⟩, ⟨67, false, (201523/1000000)⟩, ⟨34, true, (730971/1000000)⟩, ⟨678, false, (141301/1000000)⟩, ⟨346, false, (316911/1000000)⟩, ⟨46, false, (404291/1000000)⟩, ⟨78, true, (167487/500000)⟩, ⟨467, true, (13721/125000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨567, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 10, 13, 14, 20, 30, 46, 48, 49, 50, 52, 53, 54, 56, 58, 59, 60, 61] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [1, 16, 4, 19, 6], ⟨356, true, (256209/1000000)⟩⟩, ⟨.polynomial 39, [1, 19, 22, 20, 9], ⟨36, true, (169227/1000000)⟩⟩, ⟨.polynomial 8, [1, 25, 18, 9, 21, 26, 12], ⟨357, true, (132021/500000)⟩⟩, ⟨.polynomial 11, [23, 14, 20, 5, 0, 25, 16], ⟨347, true, (134293/500000)⟩⟩, ⟨.polynomial 12, [16, 6, 23, 26, 0, 25, 9], ⟨346, true, (253343/1000000)⟩⟩, ⟨.polynomial 26, [21, 7, 24, 8, 2, 26, 10], ⟨356, true, (258751/1000000)⟩⟩, ⟨.polynomial 40, [30, 25, 23, 4, 29, 0, 15], ⟨57, true, (172743/1000000)⟩⟩, ⟨.polynomial 13, [14, 23, 27, 7, 31, 26, 21], ⟨467, true, (29433/250000)⟩⟩]
def state13 : List Endpoint := [⟨467, true, (29433/250000)⟩, ⟨57, true, (172743/1000000)⟩, ⟨356, true, (258751/1000000)⟩, ⟨346, true, (253343/1000000)⟩, ⟨347, true, (134293/500000)⟩, ⟨357, true, (132021/500000)⟩, ⟨36, true, (169227/1000000)⟩, ⟨356, true, (256209/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 28, [22, 1, 5], ⟨37, false, (43971/100000)⟩⟩, ⟨.polynomial 16, [7, 0, 28], ⟨67, false, (177483/1000000)⟩⟩, ⟨.polynomial 18, [33, 10, 2], ⟨46, true, (7497/20000)⟩⟩]
def state14 : List Endpoint := [⟨46, true, (7497/20000)⟩, ⟨67, false, (177483/1000000)⟩, ⟨37, false, (43971/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨34, false, (2908323117/3465055000)⟩, ⟨346, true, (253343/1000000)⟩, ⟨46, true, (7497/20000)⟩, ⟨36, true, (169227/1000000)⟩, ⟨67, false, (177483/1000000)⟩, ⟨367, true, (93/1000)⟩, ⟨467, true, (29433/250000)⟩]
def zeroTest : BaryTest := ⟨(0,3,4),6,6,7,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-12228674977983/4308626840000000) := by decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate14 (⟨34, false, (2908323117/3465055000)⟩) (by decide +kernel), hstate14 (⟨346, true, (253343/1000000)⟩) (by decide +kernel), hstate14 (⟨46, true, (7497/20000)⟩) (by decide +kernel), hstate14 (⟨36, true, (169227/1000000)⟩) (by decide +kernel), hstate14 (⟨67, false, (177483/1000000)⟩) (by decide +kernel), hstate14 (⟨367, true, (93/1000)⟩) (by decide +kernel), hstate14 (⟨467, true, (29433/250000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmmm
