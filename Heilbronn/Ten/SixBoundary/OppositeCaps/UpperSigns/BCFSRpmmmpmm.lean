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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmp

/-! The scalar contradiction of the BC/FS route Rpmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmpmm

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-107381655899/3451250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((127014951606953/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((9464811469421/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((11042493100137/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  let tb12 := (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩]) ht4 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (3597493038151/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10294270967/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52706729033/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52706729033/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3597493038151/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3597493038151/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10294270967/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10294270967/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,6,7⟩
def clause : Clause := [[(-1,[235, 367]), (-1,[236, 357]), (1,[237, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [[(-1,[235, 567]), (1,[256, 357]), (-1,[257, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (-1,[147, 235]), (-1,[127, 345]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (-1,[567, 124]), (1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (7,1,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (2,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨2,3,5,1,6⟩
def clause : Clause := [[(1,[235, 126]), (-1,[123, 256]), (-1,[236, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨2,3,5,1,7⟩
def clause : Clause := [[(1,[235, 127]), (-1,[123, 257]), (-1,[237, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(1,[235, 156]), (-1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨5,2,3,6,8⟩
def clause : Clause := [[(1,[235, 568]), (-1,[256, 358]), (-1,[258, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨5,2,4,6,7⟩
def clause : Clause := [[(-1,[245, 567]), (1,[256, 457]), (-1,[257, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(1,[356, 167]), (-1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (6,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,0,3,7,8⟩
def clause : Clause := [[(-1,[13, 178]), (-1,[17, 138]), (1,[18, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,2,3,5,7⟩
def clause : Clause := [[(-1,[236, 567]), (-1,[256, 367]), (1,[267, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (3,8,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (-1,[236, 347]), (1,[237, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨7,2,3,5,6⟩
def clause : Clause := [[(-1,[237, 567]), (-1,[257, 367]), (1,[267, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,1,0,2,3) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.1
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.2
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 43, 22], ⟨56, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [6, 35, 23], ⟨256, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [7, 30, 23], ⟨237, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [51, 44, 49, 47, 13], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [48, 28, 46, 31, 13], ⟨358, true, (117951/1000000)⟩⟩, ⟨.polynomial 5, [40, 23, 39, 26, 2], ⟨356, true, (129087/1000000)⟩⟩, ⟨.polynomial 6, [39, 20, 38, 22, 6], ⟨247, true, (22731/200000)⟩⟩, ⟨.polynomial 7, [54, 28, 51, 35, 12], ⟨57, true, (21179/200000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (21179/200000)⟩, ⟨247, true, (22731/200000)⟩, ⟨356, true, (129087/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨237, false, (566989/1000000)⟩, ⟨256, false, (566989/1000000)⟩, ⟨56, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [52, 20, 0, 2, 7], ⟨357, true, (28317/250000)⟩⟩, ⟨.polynomial 9, [39, 0, 37, 32, 14], ⟨157, true, (62457/500000)⟩⟩, ⟨.polynomial 10, [45, 22, 38, 4, 8], ⟨357, true, (67503/500000)⟩⟩, ⟨.polynomial 11, [7, 24, 49, 34, 12], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 12, [44, 2, 42, 26, 12], ⟨127, true, (134213/1000000)⟩⟩, ⟨.polynomial 13, [33, 6, 31, 45, 32, 44, 19], ⟨167, true, (57567/500000)⟩⟩, ⟨.polynomial 14, [37, 59, 2, 48, 10, 43, 22], ⟨126, true, (59421/500000)⟩⟩, ⟨.polynomial 15, [55, 10, 52, 38, 54, 9, 23], ⟨168, true, (12481/125000)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (12481/125000)⟩, ⟨126, true, (59421/500000)⟩, ⟨167, true, (57567/500000)⟩, ⟨127, true, (134213/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨357, true, (67503/500000)⟩, ⟨157, true, (62457/500000)⟩, ⟨357, true, (28317/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [48, 10, 1, 43, 47, 39, 21], ⟨146, true, (88983/500000)⟩⟩, ⟨.polynomial 17, [49, 6, 31, 52, 4, 44, 19], ⟨247, true, (157921/1000000)⟩⟩, ⟨.polynomial 18, [47, 32, 30, 50, 46, 1, 18], ⟨267, true, (14241/100000)⟩⟩, ⟨.polynomial 19, [30, 27, 54], ⟨25, false, (615901/1000000)⟩⟩, ⟨.polynomial 20, [25, 54, 14], ⟨256, false, (265451/500000)⟩⟩, ⟨.polynomial 21, [26, 49, 10], ⟨237, false, (524983/1000000)⟩⟩, ⟨.polynomial 22, [56, 3, 40], ⟨237, true, (32841/100000)⟩⟩, ⟨.polynomial 23, [5, 51, 39], ⟨245, true, (343921/1000000)⟩⟩]
def state2 : List Endpoint := [⟨245, true, (343921/1000000)⟩, ⟨237, true, (32841/100000)⟩, ⟨237, false, (524983/1000000)⟩, ⟨256, false, (265451/500000)⟩, ⟨25, false, (615901/1000000)⟩, ⟨267, true, (14241/100000)⟩, ⟨247, true, (157921/1000000)⟩, ⟨146, true, (88983/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [52, 5, 36], ⟨256, true, (32841/100000)⟩⟩, ⟨.polynomial 25, [45, 43, 11], ⟨137, true, (150567/500000)⟩⟩, ⟨.polynomial 26, [46, 43, 10], ⟨138, true, (35731/125000)⟩⟩, ⟨.polynomial 27, [43, 41, 17], ⟨145, true, (155457/500000)⟩⟩, ⟨.polynomial 28, [2, 6], ⟨127, true, (73299/500000)⟩⟩, ⟨.polynomial 29, [65], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 30, [18], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 31, [3], ⟨134, false, (344543/500000)⟩⟩]
def state3 : List Endpoint := [⟨134, false, (344543/500000)⟩, ⟨13, true, (21567/200000)⟩, ⟨123, true, (279/1000)⟩, ⟨127, true, (73299/500000)⟩, ⟨145, true, (155457/500000)⟩, ⟨138, true, (35731/125000)⟩, ⟨137, true, (150567/500000)⟩, ⟨256, true, (32841/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨134, false, (344543/500000)⟩, ⟨13, true, (21567/200000)⟩, ⟨123, true, (279/1000)⟩, ⟨127, true, (73299/500000)⟩, ⟨138, true, (35731/125000)⟩, ⟨137, true, (150567/500000)⟩, ⟨256, true, (32841/100000)⟩, ⟨245, true, (343921/1000000)⟩, ⟨237, true, (32841/100000)⟩, ⟨237, false, (524983/1000000)⟩, ⟨256, false, (265451/500000)⟩, ⟨25, false, (615901/1000000)⟩, ⟨267, true, (14241/100000)⟩, ⟨15, true, (21567/200000)⟩, ⟨357, true, (67503/500000)⟩, ⟨356, true, (129087/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3597493038151/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 26, 32, 33, 34, 35, 36, 37, 38, 39, 40, 44, 45, 46, 47, 48, 49, 50, 52, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 69, 70, 76, 78, 80] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [33], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [23, 36, 41, 43, 4, 6, 28], ⟨167, true, (129881/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [23, 17, 8, 44, 41, 35], ⟨156, true, (347357/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [24, 17, 41, 11, 50, 4, 16], ⟨17, true, (50651/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [25, 18, 42, 12, 6, 22], ⟨137, false, (140267/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [26, 19, 43, 13, 44, 38], ⟨157, true, (132437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, false⟩, [15, 37, 18, 48, 49, 20], ⟨356, true, (146857/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [16, 38, 19, 49, 14, 44, 36], ⟨456, true, (5829/40000)⟩⟩]
def state4 : List Endpoint := [⟨456, true, (5829/40000)⟩, ⟨356, true, (146857/1000000)⟩, ⟨157, true, (132437/1000000)⟩, ⟨137, false, (140267/250000)⟩, ⟨17, true, (50651/500000)⟩, ⟨156, true, (347357/1000000)⟩, ⟨167, true, (129881/1000000)⟩, ⟨345, false, (153/500)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 3,5, false⟩, [18, 33, 20, 46, 51, 1], ⟨357, true, (29459/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [27, 6, 41, 2, 52, 11], ⟨236, true, (120383/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [28, 7, 42, 3, 9, 26], ⟨456, false, (203837/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [29, 8, 43, 4, 29], ⟨156, false, (318319/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [0, 10, 37, 6, 49, 48, 47], ⟨347, true, (147637/1000000)⟩⟩, ⟨.polynomial 33, [56, 33], ⟨258, true, (460923/1000000)⟩⟩, ⟨.polynomial 1, [35, 4, 7], ⟨256, false, (485749/1000000)⟩⟩, ⟨.polynomial 1, [36, 5, 21], ⟨356, false, (76049/250000)⟩⟩]
def state5 : List Endpoint := [⟨356, false, (76049/250000)⟩, ⟨256, false, (485749/1000000)⟩, ⟨258, true, (460923/1000000)⟩, ⟨347, true, (147637/1000000)⟩, ⟨156, false, (318319/500000)⟩, ⟨456, false, (203837/500000)⟩, ⟨236, true, (120383/1000000)⟩, ⟨357, true, (29459/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 2, [37, 54, 7], ⟨237, false, (256347/500000)⟩⟩, ⟨.polynomial 34, [7, 29, 48], ⟨237, true, (355793/1000000)⟩⟩, ⟨.polynomial 35, [50, 49, 16], ⟨137, true, (315881/1000000)⟩⟩, ⟨.polynomial 3, [67, 32, 66, 65, 30], ⟨13, true, (4843/40000)⟩⟩, ⟨.polynomial 36, [22, 26, 10, 59, 41], ⟨126, true, (32669/200000)⟩⟩, ⟨.polynomial 37, [23, 59, 3, 60, 42], ⟨127, true, (157591/1000000)⟩⟩, ⟨.polynomial 38, [68, 54, 2, 15, 40], ⟨36, true, (46961/500000)⟩⟩, ⟨.polynomial 5, [66, 54, 13, 14, 6], ⟨356, true, (160473/1000000)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (160473/1000000)⟩, ⟨36, true, (46961/500000)⟩, ⟨127, true, (157591/1000000)⟩, ⟨126, true, (32669/200000)⟩, ⟨13, true, (4843/40000)⟩, ⟨137, true, (315881/1000000)⟩, ⟨237, true, (355793/1000000)⟩, ⟨237, false, (256347/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [61, 28, 58, 57, 24], ⟨358, true, (2264/15625)⟩⟩, ⟨.polynomial 40, [61, 56, 12, 57, 20], ⟨346, true, (94821/1000000)⟩⟩, ⟨.polynomial 41, [69, 54, 33, 1, 45], ⟨345, true, (136713/1000000)⟩⟩, ⟨.polynomial 42, [66, 3, 33, 60, 48], ⟨156, true, (358219/1000000)⟩⟩, ⟨.polynomial 9, [67, 19, 66, 61, 49], ⟨157, true, (13669/100000)⟩⟩, ⟨.polynomial 10, [72, 54, 67, 5, 14], ⟨357, true, (81797/500000)⟩⟩, ⟨.polynomial 43, [36, 5, 16, 6, 51], ⟨568, true, (10089/62500)⟩⟩, ⟨.polynomial 44, [38, 56, 69, 23, 16], ⟨457, true, (46873/500000)⟩⟩]
def state7 : List Endpoint := [⟨457, true, (46873/500000)⟩, ⟨568, true, (10089/62500)⟩, ⟨357, true, (81797/500000)⟩, ⟨157, true, (13669/100000)⟩, ⟨156, true, (358219/1000000)⟩, ⟨345, true, (136713/1000000)⟩, ⟨346, true, (94821/1000000)⟩, ⟨358, true, (2264/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨457, true, (46873/500000)⟩, ⟨568, true, (10089/62500)⟩, ⟨357, true, (81797/500000)⟩, ⟨157, true, (13669/100000)⟩, ⟨156, true, (358219/1000000)⟩, ⟨345, true, (136713/1000000)⟩, ⟨346, true, (94821/1000000)⟩, ⟨358, true, (2264/15625)⟩, ⟨356, true, (160473/1000000)⟩, ⟨36, true, (46961/500000)⟩, ⟨127, true, (157591/1000000)⟩, ⟨126, true, (32669/200000)⟩, ⟨13, true, (4843/40000)⟩, ⟨137, true, (315881/1000000)⟩, ⟨237, false, (256347/500000)⟩, ⟨356, false, (76049/250000)⟩, ⟨456, false, (203837/500000)⟩, ⟨236, true, (120383/1000000)⟩, ⟨17, true, (50651/500000)⟩, ⟨345, false, (153/500)⟩, ⟨256, true, (32841/100000)⟩, ⟨25, false, (615901/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3597493038151/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 21, 22, 28, 31, 38, 43, 48, 49, 50, 51, 53, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 11, [12, 30, 45, 36, 23], ⟨15, true, (109857/1000000)⟩⟩, ⟨.polynomial 45, [36, 30, 35, 5, 16], ⟨167, true, (34487/250000)⟩⟩, ⟨.polynomial 16, [44, 10, 13, 7, 43, 38, 28], ⟨146, true, (205821/1000000)⟩⟩, ⟨.polynomial 17, [45, 5, 34, 46, 13, 8, 27], ⟨247, true, (177433/1000000)⟩⟩, ⟨.polynomial 46, [47, 35, 6, 46, 43, 42, 18], ⟨145, true, (338301/1000000)⟩⟩, ⟨.polynomial 18, [25, 36, 34, 47, 44, 2, 27], ⟨267, true, (77447/500000)⟩⟩, ⟨.polynomial 47, [38, 19, 13, 37, 43, 9, 25], ⟨178, true, (181583/1000000)⟩⟩, ⟨.polynomial 48, [43, 51, 6, 40, 19, 8, 35], ⟨168, true, (107591/1000000)⟩⟩]
def state8 : List Endpoint := [⟨168, true, (107591/1000000)⟩, ⟨178, true, (181583/1000000)⟩, ⟨267, true, (77447/500000)⟩, ⟨145, true, (338301/1000000)⟩, ⟨247, true, (177433/1000000)⟩, ⟨146, true, (205821/1000000)⟩, ⟨167, true, (34487/250000)⟩, ⟨15, true, (109857/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [25, 49, 14], ⟨234, true, (77051/250000)⟩⟩, ⟨.polynomial 20, [35, 26, 17], ⟨256, false, (472133/1000000)⟩⟩, ⟨.polynomial 21, [36, 49, 12], ⟨237, false, (99279/200000)⟩⟩, ⟨.polynomial 22, [28, 5, 45], ⟨237, true, (368277/1000000)⟩⟩, ⟨.polynomial 23, [8, 51, 12], ⟨245, true, (364179/1000000)⟩⟩, ⟨.polynomial 24, [52, 7, 42], ⟨256, true, (170447/500000)⟩⟩, ⟨.polynomial 25, [49, 48, 12], ⟨137, true, (80987/250000)⟩⟩, ⟨.polynomial 26, [50, 48, 7], ⟨138, true, (293591/1000000)⟩⟩]
def state9 : List Endpoint := [⟨138, true, (293591/1000000)⟩, ⟨137, true, (80987/250000)⟩, ⟨256, true, (170447/500000)⟩, ⟨245, true, (364179/1000000)⟩, ⟨237, true, (368277/1000000)⟩, ⟨237, false, (99279/200000)⟩, ⟨256, false, (472133/1000000)⟩, ⟨234, true, (77051/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [24, 32], ⟨346, true, (96523/1000000)⟩⟩, ⟨.polynomial 29, [8], ⟨123, true, (77051/250000)⟩⟩, ⟨.polynomial 31, [13], ⟨134, false, (661699/1000000)⟩⟩, ⟨.polynomial 32, [24], ⟨135, false, (863287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [47, 53, 64, 29, 38, 5, 13], ⟨167, true, (18797/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [47, 29, 7, 38, 68, 33, 20], ⟨16, true, (21681/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 5,1, false⟩, [48, 30, 8, 39, 62, 58], ⟨156, true, (14789/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [49, 25, 62, 11, 70, 35, 22], ⟨17, true, (13089/125000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (13089/125000)⟩, ⟨156, true, (14789/40000)⟩, ⟨16, true, (21681/200000)⟩, ⟨167, true, (18797/125000)⟩, ⟨135, false, (863287/1000000)⟩, ⟨134, false, (661699/1000000)⟩, ⟨123, true, (77051/250000)⟩, ⟨346, true, (96523/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [50, 26, 63, 12, 6, 4], ⟨137, false, (502147/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,5, false⟩, [51, 27, 64, 13, 12, 30], ⟨457, true, (48003/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [52, 28, 65, 14, 66, 62], ⟨157, true, (14233/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, false⟩, [16, 61, 21, 44, 70, 29], ⟨356, true, (33939/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,1, false⟩, [17, 62, 22, 45, 10, 3], ⟨136, false, (193639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [18, 63, 23, 46, 16, 34, 3], ⟨456, true, (3179/20000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,4, false⟩, [20, 59, 24, 69, 21, 35, 13], ⟨347, true, (37851/250000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,5, false⟩, [21, 60, 25, 70, 74, 3], ⟨357, true, (170129/1000000)⟩⟩]
def state11 : List Endpoint := [⟨357, true, (170129/1000000)⟩, ⟨347, true, (37851/250000)⟩, ⟨456, true, (3179/20000)⟩, ⟨136, false, (193639/1000000)⟩, ⟨356, true, (33939/200000)⟩, ⟨157, true, (14233/100000)⟩, ⟨457, true, (48003/500000)⟩, ⟨137, false, (502147/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨357, true, (170129/1000000)⟩, ⟨347, true, (37851/250000)⟩, ⟨456, true, (3179/20000)⟩, ⟨136, false, (193639/1000000)⟩, ⟨356, true, (33939/200000)⟩, ⟨157, true, (14233/100000)⟩, ⟨17, true, (13089/125000)⟩, ⟨156, true, (14789/40000)⟩, ⟨16, true, (21681/200000)⟩, ⟨167, true, (18797/125000)⟩, ⟨135, false, (863287/1000000)⟩, ⟨134, false, (661699/1000000)⟩, ⟨123, true, (77051/250000)⟩, ⟨138, true, (293591/1000000)⟩, ⟨256, true, (170447/500000)⟩, ⟨245, true, (364179/1000000)⟩, ⟨256, false, (472133/1000000)⟩, ⟨178, true, (181583/1000000)⟩, ⟨267, true, (77447/500000)⟩, ⟨247, true, (177433/1000000)⟩, ⟨15, true, (109857/1000000)⟩, ⟨345, true, (136713/1000000)⟩, ⟨25, false, (615901/1000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3597493038151/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 22, 25, 26, 28, 31, 37, 53, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 3,1, false⟩, [16, 26, 18, 35, 12, 10, 3], ⟨137, false, (500623/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [17, 27, 19, 36, 16, 3], ⟨457, true, (20609/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [12, 9, 33, 6, 41, 14], ⟨236, true, (67673/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [13, 10, 34, 7, 13], ⟨156, false, (37537/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 13, 34, 35, 38, 5], ⟨346, true, (106969/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 14, 31, 10, 26, 39, 0], ⟨347, true, (40893/250000)⟩⟩, ⟨.polynomial 1, [30, 3, 10], ⟨256, false, (111987/250000)⟩⟩, ⟨.polynomial 1, [31, 4, 21], ⟨356, false, (276749/1000000)⟩⟩]
def state12 : List Endpoint := [⟨356, false, (276749/1000000)⟩, ⟨256, false, (111987/250000)⟩, ⟨347, true, (40893/250000)⟩, ⟨346, true, (106969/1000000)⟩, ⟨156, false, (37537/62500)⟩, ⟨236, true, (67673/500000)⟩, ⟨457, true, (20609/200000)⟩, ⟨137, false, (500623/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 2, [32, 43, 8], ⟨237, false, (24493/50000)⟩⟩, ⟨.polynomial 34, [6, 27, 39], ⟨237, true, (9581/25000)⟩⟩, ⟨.polynomial 51, [29, 45, 8], ⟨245, true, (186739/500000)⟩⟩, ⟨.polynomial 52, [16, 37, 20], ⟨156, true, (192853/500000)⟩⟩, ⟨.polynomial 3, [55, 32, 54, 53, 34], ⟨13, true, (121381/1000000)⟩⟩, ⟨.polynomial 36, [25, 27, 10, 49, 37], ⟨126, true, (186371/1000000)⟩⟩, ⟨.polynomial 37, [26, 49, 4, 50, 38], ⟨127, true, (170697/1000000)⟩⟩, ⟨.polynomial 5, [54, 45, 12, 15, 6], ⟨356, true, (178761/1000000)⟩⟩]
def state13 : List Endpoint := [⟨356, true, (178761/1000000)⟩, ⟨127, true, (170697/1000000)⟩, ⟨126, true, (186371/1000000)⟩, ⟨13, true, (121381/1000000)⟩, ⟨156, true, (192853/500000)⟩, ⟨245, true, (186739/500000)⟩, ⟨237, true, (9581/25000)⟩, ⟨237, false, (24493/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 39, [37, 29, 49, 48, 27], ⟨358, true, (79099/500000)⟩⟩, ⟨.polynomial 40, [51, 47, 11, 48, 16], ⟨346, true, (10923/100000)⟩⟩, ⟨.polynomial 41, [57, 46, 7, 1, 41], ⟨345, true, (147771/1000000)⟩⟩, ⟨.polynomial 10, [58, 45, 54, 3, 12], ⟨357, true, (45299/250000)⟩⟩, ⟨.polynomial 44, [9, 46, 55, 22, 13], ⟨457, true, (110539/1000000)⟩⟩, ⟨.polynomial 53, [8, 38, 27, 34, 20], ⟨18, true, (21087/200000)⟩⟩, ⟨.polynomial 54, [19, 48, 36, 52, 14], ⟨267, true, (160037/1000000)⟩⟩, ⟨.polynomial 45, [54, 49, 53, 11, 15], ⟨167, true, (80433/500000)⟩⟩]
def state14 : List Endpoint := [⟨167, true, (80433/500000)⟩, ⟨267, true, (160037/1000000)⟩, ⟨18, true, (21087/200000)⟩, ⟨457, true, (110539/1000000)⟩, ⟨357, true, (45299/250000)⟩, ⟨345, true, (147771/1000000)⟩, ⟨346, true, (10923/100000)⟩, ⟨358, true, (79099/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨167, true, (80433/500000)⟩, ⟨267, true, (160037/1000000)⟩, ⟨18, true, (21087/200000)⟩, ⟨457, true, (110539/1000000)⟩, ⟨357, true, (45299/250000)⟩, ⟨345, true, (147771/1000000)⟩, ⟨346, true, (10923/100000)⟩, ⟨358, true, (79099/500000)⟩, ⟨356, true, (178761/1000000)⟩, ⟨127, true, (170697/1000000)⟩, ⟨126, true, (186371/1000000)⟩, ⟨237, false, (24493/50000)⟩, ⟨347, true, (40893/250000)⟩, ⟨236, true, (67673/500000)⟩, ⟨137, false, (500623/1000000)⟩, ⟨16, true, (21681/200000)⟩, ⟨135, false, (863287/1000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3597493038151/13805000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 18, 21, 23, 32, 34, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 15, [15, 7, 34, 26, 2, 8, 19], ⟨168, true, (22941/200000)⟩⟩, ⟨.polynomial 16, [33, 9, 11, 6, 32, 27, 19], ⟨146, true, (111523/500000)⟩⟩, ⟨.polynomial 17, [34, 6, 23, 35, 11, 7, 18], ⟨247, true, (193063/1000000)⟩⟩, ⟨.polynomial 46, [36, 24, 7, 35, 32, 31, 14], ⟨145, true, (369321/1000000)⟩⟩, ⟨.polynomial 49, [17, 35, 10], ⟨234, true, (42197/125000)⟩⟩, ⟨.polynomial 20, [23, 18, 13], ⟨256, false, (219441/500000)⟩⟩, ⟨.polynomial 21, [24, 35, 10], ⟨237, false, (478793/1000000)⟩⟩, ⟨.polynomial 22, [20, 8, 31], ⟨237, true, (388383/1000000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (388383/1000000)⟩, ⟨237, false, (478793/1000000)⟩, ⟨256, false, (219441/500000)⟩, ⟨234, true, (42197/125000)⟩, ⟨145, true, (369321/1000000)⟩, ⟨247, true, (193063/1000000)⟩, ⟨146, true, (111523/500000)⟩, ⟨168, true, (22941/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [5, 37, 11], ⟨245, true, (198301/500000)⟩⟩, ⟨.polynomial 24, [38, 10, 29], ⟨256, true, (346037/1000000)⟩⟩, ⟨.polynomial 55, [16, 35, 8], ⟨134, true, (106319/250000)⟩⟩, ⟨.polynomial 25, [36, 35, 11], ⟨137, true, (173433/500000)⟩⟩, ⟨.polynomial 26, [37, 35, 11], ⟨138, true, (60141/200000)⟩⟩, ⟨.polynomial 56, [0, 27], ⟨378, true, (153549/1000000)⟩⟩, ⟨.polynomial 29, [9], ⟨123, true, (42197/125000)⟩⟩, ⟨.polynomial 31, [11], ⟨134, false, (630679/1000000)⟩⟩]
def state16 : List Endpoint := [⟨134, false, (630679/1000000)⟩, ⟨123, true, (42197/125000)⟩, ⟨378, true, (153549/1000000)⟩, ⟨138, true, (60141/200000)⟩, ⟨137, true, (173433/500000)⟩, ⟨134, true, (106319/250000)⟩, ⟨256, true, (346037/1000000)⟩, ⟨245, true, (198301/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 32, [21], ⟨135, false, (852229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [35, 21, 46, 9, 2, 0], ⟨137, false, (460663/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,5, false⟩, [36, 22, 47, 10, 9, 23], ⟨457, true, (113687/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [37, 23, 48, 11, 49, 45], ⟨157, true, (74211/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,4, false⟩, [13, 44, 21, 33, 15, 32], ⟨346, true, (111809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, false⟩, [14, 45, 22, 34, 54, 25], ⟨356, true, (93011/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,1, false⟩, [15, 46, 23, 35, 7, 4], ⟨136, false, (75819/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [16, 47, 24, 36, 14, 28, 4], ⟨456, true, (2813/15625)⟩⟩]
def state17 : List Endpoint := [⟨456, true, (2813/15625)⟩, ⟨136, false, (75819/500000)⟩, ⟨356, true, (93011/500000)⟩, ⟨346, true, (111809/1000000)⟩, ⟨157, true, (74211/500000)⟩, ⟨457, true, (113687/1000000)⟩, ⟨137, false, (460663/1000000)⟩, ⟨135, false, (852229/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 3,4, false⟩, [18, 44, 25, 53, 19, 29, 3], ⟨347, true, (86381/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,5, false⟩, [19, 45, 26, 54, 58, 3], ⟨357, true, (93239/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,1, false⟩, [20, 46, 27, 55, 11, 9, 3], ⟨137, false, (451651/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [21, 47, 28, 56, 18, 3], ⟨457, true, (122189/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [11, 8, 16, 2, 11], ⟨157, false, (63777/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [2, 29, 53, 54, 14, 21], ⟨236, true, (149483/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 30, 54, 55, 19, 5], ⟨346, true, (61571/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [4, 31, 55, 56, 18, 17], ⟨368, true, (18707/200000)⟩⟩]
def state18 : List Endpoint := [⟨368, true, (18707/200000)⟩, ⟨346, true, (61571/500000)⟩, ⟨236, true, (149483/1000000)⟩, ⟨157, false, (63777/200000)⟩, ⟨457, true, (122189/1000000)⟩, ⟨137, false, (451651/1000000)⟩, ⟨357, true, (93239/500000)⟩, ⟨347, true, (86381/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨368, true, (18707/200000)⟩, ⟨346, true, (61571/500000)⟩, ⟨236, true, (149483/1000000)⟩, ⟨157, false, (63777/200000)⟩, ⟨457, true, (122189/1000000)⟩, ⟨137, false, (451651/1000000)⟩, ⟨357, true, (93239/500000)⟩, ⟨157, true, (74211/500000)⟩, ⟨135, false, (852229/1000000)⟩, ⟨134, false, (630679/1000000)⟩, ⟨123, true, (42197/125000)⟩, ⟨134, true, (106319/250000)⟩, ⟨256, true, (346037/1000000)⟩, ⟨247, true, (193063/1000000)⟩, ⟨168, true, (22941/200000)⟩, ⟨167, true, (80433/500000)⟩, ⟨267, true, (160037/1000000)⟩, ⟨345, true, (147771/1000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨567, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨235, true, (347/500)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 12, 15, 16, 17, 21, 22, 29, 31, 32, 33, 37, 49, 50, 52, 54, 56, 57, 58, 59, 61, 63, 65] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [5, 15, 22, 23, 8, 3], ⟨156, false, (141731/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [0, 16, 21, 8, 18, 12, 2], ⟨347, true, (179693/1000000)⟩⟩, ⟨.polynomial 57, [4, 29, 3], ⟨234, true, (117/320)⟩⟩, ⟨.polynomial 1, [22, 5, 15], ⟨356, false, (257469/1000000)⟩⟩, ⟨.polynomial 2, [23, 30, 10], ⟨237, false, (473511/1000000)⟩⟩, ⟨.polynomial 34, [7, 21, 27], ⟨237, true, (10063/25000)⟩⟩, ⟨.polynomial 34, [1, 8, 28], ⟨267, false, (57757/250000)⟩⟩, ⟨.polynomial 51, [20, 33, 11], ⟨245, true, (102063/250000)⟩⟩]
def state19 : List Endpoint := [⟨245, true, (102063/250000)⟩, ⟨267, false, (57757/250000)⟩, ⟨237, true, (10063/25000)⟩, ⟨237, false, (473511/1000000)⟩, ⟨356, false, (257469/1000000)⟩, ⟨234, true, (117/320)⟩, ⟨347, true, (179693/1000000)⟩, ⟨156, false, (141731/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [31, 8, 22], ⟨138, true, (7531/25000)⟩⟩, ⟨.polynomial 59, [6, 31, 11, 7, 4], ⟨346, true, (64269/500000)⟩⟩, ⟨.polynomial 60, [20, 32, 4, 33, 15], ⟨236, true, (76197/500000)⟩⟩, ⟨.polynomial 39, [28, 2, 36, 35, 20], ⟨358, true, (172919/1000000)⟩⟩, ⟨.polynomial 41, [40, 33, 4, 0, 30], ⟨345, true, (16153/100000)⟩⟩, ⟨.polynomial 54, [2, 33, 25, 35, 9], ⟨267, true, (180037/1000000)⟩⟩, ⟨.polynomial 61, [8, 34, 40, 36, 7], ⟨357, true, (19947/100000)⟩⟩, ⟨.polynomial 49, [4, 42, 5], ⟨234, true, (93483/250000)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (93483/250000)⟩, ⟨357, true, (19947/100000)⟩, ⟨267, true, (180037/1000000)⟩, ⟨345, true, (16153/100000)⟩, ⟨358, true, (172919/1000000)⟩, ⟨236, true, (76197/500000)⟩, ⟨346, true, (64269/500000)⟩, ⟨138, true, (7531/25000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨234, true, (93483/250000)⟩, ⟨357, true, (19947/100000)⟩, ⟨267, true, (180037/1000000)⟩, ⟨345, true, (16153/100000)⟩, ⟨236, true, (76197/500000)⟩, ⟨235, false, (189/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 5, 35, 38, 39, 42] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 21, [5, 8, 1], ⟨237, false, (460519/1000000)⟩⟩, ⟨.polynomial 22, [5, 3, 7], ⟨237, true, (425431/1000000)⟩⟩, ⟨.polynomial 29, [2], ⟨123, true, (93483/250000)⟩⟩, ⟨.polynomial 32, [6], ⟨135, false, (83847/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [9, 5, 12, 2, 1, 0], ⟨137, false, (206871/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,1, false⟩, [4, 11, 7, 9, 2, 0], ⟨136, false, (3717/40000)⟩⟩]
def state21 : List Endpoint := [⟨136, false, (3717/40000)⟩, ⟨137, false, (206871/500000)⟩, ⟨135, false, (83847/100000)⟩, ⟨123, true, (93483/250000)⟩, ⟨237, true, (425431/1000000)⟩, ⟨237, false, (460519/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  exact false_of_endpoints (index := areaIndex (3,1,6))
    (l := 13) (u := 0) (low := (93/1000)) (high := (3717/40000))
    hstate21 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsRpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmpmm
