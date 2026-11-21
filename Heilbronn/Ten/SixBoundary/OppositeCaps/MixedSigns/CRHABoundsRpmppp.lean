module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the HA/CR route BoundsRpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.BoundsRpmppp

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

open MixedSigns.CR_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,0) true, Bracket.fact (7,5,8) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (1,7,4) true, Bracket.fact (3,6,5) false, Bracket.fact (2,6,5) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,7,4) true) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (2,6,5) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .hull 5, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 3, .hull 4, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,5,8) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,0) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (6,9,4) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (9,2,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (-1,[13, 56]), (1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(-1,[134, 78]), (-1,[148, 37]), (1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 8 2 4 7 9
def clause : Clause := [[(-1,[247, 89]), (1,[479, 28]), (-1,[279, 48]), (-1,[249, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 4 0 1 7 8
def clause : Clause := [[(-1,[17, 248]), (1,[178, 24]), (-1,[78, 124]), (-1,[18, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 7 8 9
def clause : Clause := [[(-1,[78, 249]), (1,[789, 24]), (-1,[89, 247]), (-1,[79, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def terms : SignedPoly := earSupportTerms (9,5,4,3,0) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(1,[47, 138]), (-1,[478, 13]), (-1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 5 4 3 0 false (38/125) (351/1000) (66/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,3) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 4 3 true
              [(-1,[]), (-1,[2, 3]), (1,[3, 4]), (1,[2])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,3,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,0) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 55, 53], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [64, 54, 63, 56, 6], ⟨36, true, (99119/1000000)⟩⟩, ⟨.polynomial 2, [65, 26, 56, 35, 8], ⟨359, true, (107143/1000000)⟩⟩, ⟨.polynomial 3, [59, 30, 56, 31, 12], ⟨156, true, (99119/1000000)⟩⟩, ⟨.polynomial 4, [32, 18, 31, 22, 3], ⟨139, true, (1269/12500)⟩⟩, ⟨.polynomial 5, [32, 59, 19, 68, 0, 60, 10], ⟨369, true, (7089/62500)⟩⟩, ⟨.polynomial 6, [38, 52, 29, 67, 35, 58, 6], ⟨47, true, (107343/1000000)⟩⟩, ⟨.polynomial 7, [46, 51, 41, 65, 44, 53, 17], ⟨479, true, (21037/200000)⟩⟩]
def state0 : List Endpoint := [⟨479, true, (21037/200000)⟩, ⟨47, true, (107343/1000000)⟩, ⟨369, true, (7089/62500)⟩, ⟨139, true, (1269/12500)⟩, ⟨156, true, (99119/1000000)⟩, ⟨359, true, (107143/1000000)⟩, ⟨36, true, (99119/1000000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [40, 55, 35, 65, 39, 58, 15], ⟨146, true, (54427/500000)⟩⟩, ⟨.polynomial 9, [61, 47, 55, 50, 60, 48, 21], ⟨178, true, (33103/250000)⟩⟩, ⟨.polynomial 10, [56, 47, 54, 49, 55, 48, 22], ⟨789, true, (112813/1000000)⟩⟩, ⟨.polynomial 11, [70, 6, 58, 43, 68, 38, 20], ⟨469, true, (7089/62500)⟩⟩, ⟨.polynomial 12, [67, 7, 59, 40, 66, 39, 21], ⟨569, true, (7089/62500)⟩⟩, ⟨.polynomial 13, [11, 60, 7], ⟨39, true, (305543/1000000)⟩⟩, ⟨.polynomial 14, [73, 67, 5], ⟨14, true, (147427/500000)⟩⟩, ⟨.polynomial 15, [74, 62, 3], ⟨49, true, (9357/31250)⟩⟩]
def state1 : List Endpoint := [⟨49, true, (9357/31250)⟩, ⟨14, true, (147427/500000)⟩, ⟨39, true, (305543/1000000)⟩, ⟨569, true, (7089/62500)⟩, ⟨469, true, (7089/62500)⟩, ⟨789, true, (112813/1000000)⟩, ⟨178, true, (33103/250000)⟩, ⟨146, true, (54427/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [71, 69, 12], ⟨15, true, (285119/1000000)⟩⟩, ⟨.polynomial 17, [72, 64, 4], ⟨59, true, (9357/31250)⟩⟩, ⟨.polynomial 18, [57, 52, 10], ⟨249, true, (58237/200000)⟩⟩, ⟨.polynomial 19, [71, 30], ⟨127, true, (80399/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [32, 59, 13, 85, 80, 62, 49], ⟨378, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [31, 56, 67, 86, 32, 24], ⟨17, false, (579687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [32, 57, 68, 87, 81, 62, 43], ⟨467, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [33, 58, 69, 88, 7, 4, 42], ⟨479, true, (79187/500000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (79187/500000)⟩, ⟨467, true, (123053/1000000)⟩, ⟨17, false, (579687/1000000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨249, true, (58237/200000)⟩, ⟨59, true, (9357/31250)⟩, ⟨15, true, (285119/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,8, true⟩, [33, 51, 77, 22, 32, 24], ⟨368, false, (576649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [34, 52, 78, 23, 8, 53], ⟨156, true, (99981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [35, 53, 79, 24, 8, 23, 44], ⟨569, true, (1551/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [35, 6, 73, 88, 12, 59, 50], ⟨147, true, (37591/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [36, 7, 74, 89, 10, 25, 44], ⟨579, true, (34407/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [34, 3, 82, 84, 75, 46, 19], ⟨678, true, (98553/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [34, 3, 77, 85, 93, 16], ⟨36, true, (102859/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [9, 46, 80, 84, 15, 53, 7], ⟨469, true, (34151/250000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (34151/250000)⟩, ⟨36, true, (102859/1000000)⟩, ⟨678, true, (98553/1000000)⟩, ⟨579, true, (34407/250000)⟩, ⟨147, true, (37591/200000)⟩, ⟨569, true, (1551/12500)⟩, ⟨156, true, (99981/1000000)⟩, ⟨368, false, (576649/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨469, true, (34151/250000)⟩, ⟨36, true, (102859/1000000)⟩, ⟨678, true, (98553/1000000)⟩, ⟨579, true, (34407/250000)⟩, ⟨147, true, (37591/200000)⟩, ⟨368, false, (576649/1000000)⟩, ⟨479, true, (79187/500000)⟩, ⟨467, true, (123053/1000000)⟩, ⟨17, false, (579687/1000000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨59, true, (9357/31250)⟩, ⟨789, true, (112813/1000000)⟩, ⟨178, true, (33103/250000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 14, 21, 22, 32, 33, 34, 35, 37, 39, 40, 41, 42, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 90, 91, 96, 98, 99, 100] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [8, 25, 54, 58, 11, 28, 3], ⟨569, true, (33319/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [9, 26, 55, 59, 50, 25, 13], ⟨689, true, (63009/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [7, 4, 11, 36, 67, 65, 64], ⟨27, true, (122997/1000000)⟩⟩, ⟨.polynomial 20, [14, 22], ⟨359, true, (119847/1000000)⟩⟩, ⟨.polynomial 21, [1, 55, 47], ⟨28, true, (308997/1000000)⟩⟩, ⟨.polynomial 22, [6, 63, 41], ⟨13, true, (288859/1000000)⟩⟩, ⟨.polynomial 23, [67, 58, 6], ⟨49, true, (80651/250000)⟩⟩, ⟨.polynomial 24, [66, 59, 6], ⟨59, true, (79819/250000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (79819/250000)⟩, ⟨49, true, (80651/250000)⟩, ⟨13, true, (288859/1000000)⟩, ⟨28, true, (308997/1000000)⟩, ⟨359, true, (119847/1000000)⟩, ⟨27, true, (122997/1000000)⟩, ⟨689, true, (63009/500000)⟩, ⟨569, true, (33319/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 25, [61, 60, 6], ⟨89, true, (156009/500000)⟩⟩, ⟨.polynomial 26, [55, 19, 13], ⟨124, true, (441753/1000000)⟩⟩, ⟨.polynomial 27, [56, 54, 17], ⟨246, true, (309053/1000000)⟩⟩, ⟨.polynomial 28, [57, 53, 17], ⟨249, true, (172187/500000)⟩⟩, ⟨.polynomial 29, [51, 46, 19], ⟨346, true, (309053/1000000)⟩⟩, ⟨.polynomial 30, [48, 22, 26], ⟨138, true, (343481/1000000)⟩⟩, ⟨.polynomial 31, [48, 23, 16], ⟨368, true, (154811/500000)⟩⟩, ⟨.polynomial 32, [56, 1, 53, 52, 30], ⟨358, true, (11679/125000)⟩⟩]
def state5 : List Endpoint := [⟨358, true, (11679/125000)⟩, ⟨368, true, (154811/500000)⟩, ⟨138, true, (343481/1000000)⟩, ⟨346, true, (309053/1000000)⟩, ⟨249, true, (172187/500000)⟩, ⟨246, true, (309053/1000000)⟩, ⟨124, true, (441753/1000000)⟩, ⟨89, true, (156009/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 33, [53, 1, 0, 52, 30], ⟨356, true, (203041/1000000)⟩⟩, ⟨.polynomial 8, [57, 69, 53, 10, 4, 72, 36], ⟨146, true, (14627/125000)⟩⟩, ⟨.polynomial 34, [55, 70, 54, 10, 1, 73, 37], ⟨156, true, (1049/10000)⟩⟩, ⟨.polynomial 35, [55, 10, 4, 74, 5, 71, 38], ⟨168, true, (53469/500000)⟩⟩, ⟨.polynomial 9, [77, 65, 71, 10, 76, 66, 43], ⟨178, true, (134749/1000000)⟩⟩, ⟨.polynomial 10, [72, 9, 12, 67, 71, 66, 44], ⟨789, true, (63037/500000)⟩⟩, ⟨.polynomial 36, [16, 65, 57, 17, 79, 69, 38], ⟨37, true, (48579/500000)⟩⟩, ⟨.polynomial 37, [53, 17, 74, 63, 83, 58, 37], ⟨47, true, (1698/15625)⟩⟩]
def state6 : List Endpoint := [⟨47, true, (1698/15625)⟩, ⟨37, true, (48579/500000)⟩, ⟨789, true, (63037/500000)⟩, ⟨178, true, (134749/1000000)⟩, ⟨168, true, (53469/500000)⟩, ⟨156, true, (1049/10000)⟩, ⟨146, true, (14627/125000)⟩, ⟨356, true, (203041/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [1, 75, 33], ⟨38, true, (308227/1000000)⟩⟩, ⟨.polynomial 14, [86, 83, 7], ⟨14, true, (37877/125000)⟩⟩, ⟨.polynomial 16, [85, 84, 7], ⟨15, true, (2909/10000)⟩⟩, ⟨.polynomial 39, [85, 80, 7], ⟨18, true, (146469/500000)⟩⟩, ⟨.polynomial 40, [1], ⟨13, true, (2909/10000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [52, 75, 5, 26, 4, 76, 67], ⟨378, true, (15251/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [52, 73, 81, 27, 91, 19, 61], ⟨467, true, (31977/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [53, 74, 82, 28, 24, 19, 60], ⟨479, true, (85357/500000)⟩⟩]
def state7 : List Endpoint := [⟨479, true, (85357/500000)⟩, ⟨467, true, (31977/250000)⟩, ⟨378, true, (15251/125000)⟩, ⟨13, true, (2909/10000)⟩, ⟨18, true, (146469/500000)⟩, ⟨15, true, (2909/10000)⟩, ⟨14, true, (37877/125000)⟩, ⟨38, true, (308227/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨479, true, (85357/500000)⟩, ⟨467, true, (31977/250000)⟩, ⟨378, true, (15251/125000)⟩, ⟨13, true, (2909/10000)⟩, ⟨18, true, (146469/500000)⟩, ⟨14, true, (37877/125000)⟩, ⟨37, true, (48579/500000)⟩, ⟨789, true, (63037/500000)⟩, ⟨178, true, (134749/1000000)⟩, ⟨156, true, (1049/10000)⟩, ⟨89, true, (156009/500000)⟩, ⟨59, true, (79819/250000)⟩, ⟨49, true, (80651/250000)⟩, ⟨28, true, (308997/1000000)⟩, ⟨359, true, (119847/1000000)⟩, ⟨368, false, (576649/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 6, 9, 10, 11, 13, 23, 24, 25, 27, 28, 37, 42, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [23, 2, 53, 6, 24, 20], ⟨17, false, (578349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [24, 3, 54, 7, 6, 44, 37], ⟨147, true, (95533/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [25, 4, 55, 8, 13, 16, 31], ⟨579, true, (72651/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [24, 12, 62, 63, 56, 33, 11], ⟨678, true, (49441/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [3, 32, 60, 63, 16, 39, 4], ⟨469, true, (142417/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [4, 33, 61, 64, 16, 36, 2], ⟨569, true, (34449/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [5, 34, 62, 65, 16, 33, 13], ⟨689, true, (133537/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [22, 3, 9, 44, 72, 70, 20], ⟨27, true, (25567/200000)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (25567/200000)⟩, ⟨689, true, (133537/1000000)⟩, ⟨569, true, (34449/250000)⟩, ⟨469, true, (142417/1000000)⟩, ⟨678, true, (49441/500000)⟩, ⟨579, true, (72651/500000)⟩, ⟨147, true, (95533/500000)⟩, ⟨17, false, (578349/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 20, [19, 30], ⟨359, true, (127793/1000000)⟩⟩, ⟨.polynomial 21, [1, 62, 55], ⟨28, true, (62767/200000)⟩⟩, ⟨.polynomial 23, [72, 64, 5], ⟨49, true, (328417/1000000)⟩⟩, ⟨.polynomial 24, [71, 65, 5], ⟨59, true, (80949/250000)⟩⟩, ⟨.polynomial 25, [67, 66, 5], ⟨89, true, (319537/1000000)⟩⟩, ⟨.polynomial 26, [62, 29, 11], ⟨124, true, (6951/15625)⟩⟩, ⟨.polynomial 27, [63, 61, 15], ⟨246, true, (78477/250000)⟩⟩, ⟨.polynomial 28, [64, 60, 15], ⟨249, true, (178357/500000)⟩⟩]
def state9 : List Endpoint := [⟨249, true, (178357/500000)⟩, ⟨246, true, (78477/250000)⟩, ⟨124, true, (6951/15625)⟩, ⟨89, true, (319537/1000000)⟩, ⟨59, true, (80949/250000)⟩, ⟨49, true, (328417/1000000)⟩, ⟨28, true, (62767/200000)⟩, ⟨359, true, (127793/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 29, [58, 53, 17], ⟨346, true, (78477/250000)⟩⟩, ⟨.polynomial 30, [55, 19, 25], ⟨138, true, (349757/1000000)⟩⟩, ⟨.polynomial 31, [55, 20, 14], ⟨368, true, (31389/100000)⟩⟩, ⟨.polynomial 32, [63, 1, 60, 59, 37], ⟨358, true, (23579/250000)⟩⟩, ⟨.polynomial 33, [60, 1, 0, 59, 37], ⟨356, true, (41157/200000)⟩⟩, ⟨.polynomial 8, [64, 75, 60, 10, 4, 78, 43], ⟨146, true, (59099/500000)⟩⟩, ⟨.polynomial 34, [62, 76, 61, 10, 1, 79, 44], ⟨156, true, (21141/200000)⟩⟩, ⟨.polynomial 35, [62, 10, 4, 80, 5, 77, 45], ⟨168, true, (108939/1000000)⟩⟩]
def state10 : List Endpoint := [⟨168, true, (108939/1000000)⟩, ⟨156, true, (21141/200000)⟩, ⟨146, true, (59099/500000)⟩, ⟨356, true, (41157/200000)⟩, ⟨358, true, (23579/250000)⟩, ⟨368, true, (31389/100000)⟩, ⟨138, true, (349757/1000000)⟩, ⟨346, true, (78477/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 9, [82, 72, 77, 10, 28, 73, 50], ⟨178, true, (137047/1000000)⟩⟩, ⟨.polynomial 10, [78, 9, 12, 74, 77, 73, 51], ⟨789, true, (128751/1000000)⟩⟩, ⟨.polynomial 36, [29, 72, 64, 16, 84, 76, 45], ⟨37, true, (306/3125)⟩⟩, ⟨.polynomial 37, [60, 30, 80, 70, 88, 65, 44], ⟨47, true, (108947/1000000)⟩⟩, ⟨.polynomial 38, [1, 81, 30], ⟨38, true, (9779/31250)⟩⟩, ⟨.polynomial 14, [91, 88, 7], ⟨14, true, (152099/500000)⟩⟩, ⟨.polynomial 16, [90, 89, 7], ⟨15, true, (58341/200000)⟩⟩, ⟨.polynomial 39, [90, 86, 7], ⟨18, true, (294939/1000000)⟩⟩]
def state11 : List Endpoint := [⟨18, true, (294939/1000000)⟩, ⟨15, true, (58341/200000)⟩, ⟨14, true, (152099/500000)⟩, ⟨38, true, (9779/31250)⟩, ⟨47, true, (108947/1000000)⟩, ⟨37, true, (306/3125)⟩, ⟨789, true, (128751/1000000)⟩, ⟨178, true, (137047/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 40, [1], ⟨13, true, (58341/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [59, 82, 5, 25, 4, 83, 74], ⟨378, true, (61321/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [59, 80, 87, 26, 96, 19, 68], ⟨467, true, (128693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [60, 81, 88, 27, 24, 19, 67], ⟨479, true, (173647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [59, 2, 89, 9, 60, 56], ⟨17, false, (577519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [60, 3, 90, 10, 7, 80, 73], ⟨147, true, (3831/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [61, 4, 91, 11, 26, 29, 67], ⟨579, true, (73899/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [60, 16, 98, 99, 92, 69, 14], ⟨678, true, (49603/500000)⟩⟩]
def state12 : List Endpoint := [⟨678, true, (49603/500000)⟩, ⟨579, true, (73899/500000)⟩, ⟨147, true, (3831/20000)⟩, ⟨17, false, (577519/1000000)⟩, ⟨479, true, (173647/1000000)⟩, ⟨467, true, (128693/1000000)⟩, ⟨378, true, (61321/500000)⟩, ⟨13, true, (58341/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨678, true, (49603/500000)⟩, ⟨579, true, (73899/500000)⟩, ⟨147, true, (3831/20000)⟩, ⟨17, false, (577519/1000000)⟩, ⟨479, true, (173647/1000000)⟩, ⟨467, true, (128693/1000000)⟩, ⟨378, true, (61321/500000)⟩, ⟨13, true, (58341/200000)⟩, ⟨18, true, (294939/1000000)⟩, ⟨789, true, (128751/1000000)⟩, ⟨178, true, (137047/1000000)⟩, ⟨89, true, (319537/1000000)⟩, ⟨59, true, (80949/250000)⟩, ⟨49, true, (328417/1000000)⟩, ⟨28, true, (62767/200000)⟩, ⟨368, false, (576649/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 27, 28, 29, 30, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [3, 28, 56, 59, 13, 35, 4], ⟨469, true, (17987/125000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [4, 29, 57, 60, 13, 32, 2], ⟨569, true, (13899/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [5, 30, 58, 61, 13, 29, 11], ⟨689, true, (135237/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [18, 3, 9, 40, 68, 66, 17], ⟨27, true, (25723/200000)⟩⟩, ⟨.polynomial 20, [16, 26], ⟨359, true, (64801/500000)⟩⟩, ⟨.polynomial 21, [1, 58, 51], ⟨28, true, (62923/200000)⟩⟩, ⟨.polynomial 23, [68, 60, 5], ⟨49, true, (41237/125000)⟩⟩, ⟨.polynomial 24, [67, 61, 5], ⟨59, true, (32499/100000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (32499/100000)⟩, ⟨49, true, (41237/125000)⟩, ⟨28, true, (62923/200000)⟩, ⟨359, true, (64801/500000)⟩, ⟨27, true, (25723/200000)⟩, ⟨689, true, (135237/1000000)⟩, ⟨569, true, (13899/100000)⟩, ⟨469, true, (17987/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [63, 62, 5], ⟨89, true, (321237/1000000)⟩⟩, ⟨.polynomial 26, [58, 25, 11], ⟨124, true, (111337/250000)⟩⟩, ⟨.polynomial 27, [59, 57, 15], ⟨246, true, (314693/1000000)⟩⟩, ⟨.polynomial 28, [60, 56, 15], ⟨249, true, (359647/1000000)⟩⟩, ⟨.polynomial 29, [54, 49, 17], ⟨346, true, (314693/1000000)⟩⟩, ⟨.polynomial 30, [51, 19, 23], ⟨138, true, (352689/1000000)⟩⟩, ⟨.polynomial 31, [51, 20, 14], ⟨368, true, (9839/31250)⟩⟩, ⟨.polynomial 32, [59, 1, 56, 55, 33], ⟨358, true, (94729/1000000)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (94729/1000000)⟩, ⟨368, true, (9839/31250)⟩, ⟨138, true, (352689/1000000)⟩, ⟨346, true, (314693/1000000)⟩, ⟨249, true, (359647/1000000)⟩, ⟨246, true, (314693/1000000)⟩, ⟨124, true, (111337/250000)⟩, ⟨89, true, (321237/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [56, 1, 0, 55, 33], ⟨356, true, (20643/100000)⟩⟩, ⟨.polynomial 8, [60, 71, 56, 10, 4, 74, 39], ⟨146, true, (7403/62500)⟩⟩, ⟨.polynomial 34, [58, 72, 57, 10, 1, 75, 40], ⟨156, true, (105909/1000000)⟩⟩, ⟨.polynomial 35, [58, 10, 4, 76, 5, 73, 41], ⟨168, true, (54779/500000)⟩⟩, ⟨.polynomial 9, [78, 68, 73, 10, 28, 69, 46], ⟨178, true, (68691/500000)⟩⟩, ⟨.polynomial 10, [74, 9, 12, 70, 73, 69, 47], ⟨789, true, (207/1600)⟩⟩, ⟨.polynomial 36, [29, 68, 60, 16, 80, 72, 41], ⟨37, true, (19619/200000)⟩⟩, ⟨.polynomial 37, [56, 30, 76, 66, 84, 61, 40], ⟨47, true, (21811/200000)⟩⟩]
def state15 : List Endpoint := [⟨47, true, (21811/200000)⟩, ⟨37, true, (19619/200000)⟩, ⟨789, true, (207/1600)⟩, ⟨178, true, (68691/500000)⟩, ⟨168, true, (54779/500000)⟩, ⟨156, true, (105909/1000000)⟩, ⟨146, true, (7403/62500)⟩, ⟨356, true, (20643/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [1, 77, 30], ⟨38, true, (313737/1000000)⟩⟩, ⟨.polynomial 14, [87, 84, 7], ⟨14, true, (4757/15625)⟩⟩, ⟨.polynomial 16, [86, 85, 7], ⟨15, true, (291909/1000000)⟩⟩, ⟨.polynomial 39, [86, 82, 7], ⟨18, true, (147779/500000)⟩⟩, ⟨.polynomial 40, [1], ⟨13, true, (291909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [55, 78, 5, 25, 4, 79, 70], ⟨378, true, (122751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [55, 76, 83, 26, 92, 19, 64], ⟨467, true, (6441/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [56, 77, 84, 27, 24, 19, 63], ⟨479, true, (4359/25000)⟩⟩]
def state16 : List Endpoint := [⟨479, true, (4359/25000)⟩, ⟨467, true, (6441/50000)⟩, ⟨378, true, (122751/1000000)⟩, ⟨13, true, (291909/1000000)⟩, ⟨18, true, (147779/500000)⟩, ⟨15, true, (291909/1000000)⟩, ⟨14, true, (4757/15625)⟩, ⟨38, true, (313737/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨479, true, (4359/25000)⟩, ⟨467, true, (6441/50000)⟩, ⟨378, true, (122751/1000000)⟩, ⟨13, true, (291909/1000000)⟩, ⟨18, true, (147779/500000)⟩, ⟨14, true, (4757/15625)⟩, ⟨37, true, (19619/200000)⟩, ⟨789, true, (207/1600)⟩, ⟨178, true, (68691/500000)⟩, ⟨156, true, (105909/1000000)⟩, ⟨89, true, (321237/1000000)⟩, ⟨59, true, (32499/100000)⟩, ⟨49, true, (41237/125000)⟩, ⟨28, true, (62923/200000)⟩, ⟨359, true, (64801/500000)⟩, ⟨368, false, (576649/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 6, 9, 10, 11, 13, 23, 24, 25, 26, 27, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [23, 2, 53, 6, 24, 20], ⟨17, false, (577377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [24, 3, 54, 7, 6, 44, 37], ⟨147, true, (191643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [25, 4, 55, 8, 13, 16, 31], ⟨579, true, (148389/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [24, 12, 62, 63, 56, 33, 11], ⟨678, true, (99253/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [3, 32, 60, 63, 16, 39, 4], ⟨469, true, (72131/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [4, 33, 61, 64, 16, 36, 2], ⟨569, true, (139289/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [5, 34, 62, 65, 16, 33, 13], ⟨689, true, (135621/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [22, 3, 9, 44, 72, 70, 20], ⟨27, true, (128741/1000000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (128741/1000000)⟩, ⟨689, true, (135621/1000000)⟩, ⟨569, true, (139289/1000000)⟩, ⟨469, true, (72131/500000)⟩, ⟨678, true, (99253/1000000)⟩, ⟨579, true, (148389/1000000)⟩, ⟨147, true, (191643/1000000)⟩, ⟨17, false, (577377/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 20, [19, 30], ⟨359, true, (813/6250)⟩⟩, ⟨.polynomial 21, [1, 62, 55], ⟨28, true, (314741/1000000)⟩⟩, ⟨.polynomial 23, [72, 64, 5], ⟨49, true, (165131/500000)⟩⟩, ⟨.polynomial 24, [71, 65, 5], ⟨59, true, (325289/1000000)⟩⟩, ⟨.polynomial 25, [67, 66, 5], ⟨89, true, (321621/1000000)⟩⟩, ⟨.polynomial 26, [62, 29, 11], ⟨124, true, (445441/1000000)⟩⟩, ⟨.polynomial 27, [63, 61, 15], ⟨246, true, (15741/50000)⟩⟩, ⟨.polynomial 28, [64, 60, 15], ⟨249, true, (9009/25000)⟩⟩]
def state18 : List Endpoint := [⟨249, true, (9009/25000)⟩, ⟨246, true, (15741/50000)⟩, ⟨124, true, (445441/1000000)⟩, ⟨89, true, (321621/1000000)⟩, ⟨59, true, (325289/1000000)⟩, ⟨49, true, (165131/500000)⟩, ⟨28, true, (314741/1000000)⟩, ⟨359, true, (813/6250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 29, [58, 53, 17], ⟨346, true, (15741/50000)⟩⟩, ⟨.polynomial 30, [55, 19, 25], ⟨138, true, (353133/1000000)⟩⟩, ⟨.polynomial 31, [55, 20, 14], ⟨368, true, (78751/250000)⟩⟩, ⟨.polynomial 32, [63, 1, 60, 59, 37], ⟨358, true, (11849/125000)⟩⟩, ⟨.polynomial 33, [60, 1, 0, 59, 37], ⟨356, true, (103267/500000)⟩⟩, ⟨.polynomial 8, [64, 75, 60, 10, 4, 78, 43], ⟨146, true, (118503/1000000)⟩⟩, ⟨.polynomial 34, [62, 76, 61, 10, 1, 79, 44], ⟨156, true, (52977/500000)⟩⟩, ⟨.polynomial 35, [62, 10, 4, 80, 5, 77, 45], ⟨168, true, (109667/1000000)⟩⟩]
def state19 : List Endpoint := [⟨168, true, (109667/1000000)⟩, ⟨156, true, (52977/500000)⟩, ⟨146, true, (118503/1000000)⟩, ⟨356, true, (103267/500000)⟩, ⟨358, true, (11849/125000)⟩, ⟨368, true, (78751/250000)⟩, ⟨138, true, (353133/1000000)⟩, ⟨346, true, (15741/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 9, [82, 72, 77, 10, 28, 73, 50], ⟨178, true, (68739/500000)⟩⟩, ⟨.polynomial 10, [78, 9, 12, 74, 77, 73, 51], ⟨789, true, (129523/1000000)⟩⟩, ⟨.polynomial 36, [29, 72, 64, 16, 84, 76, 45], ⟨37, true, (24533/250000)⟩⟩, ⟨.polynomial 37, [60, 30, 80, 70, 88, 65, 44], ⟨47, true, (109083/1000000)⟩⟩, ⟨.polynomial 38, [1, 81, 30], ⟨38, true, (313883/1000000)⟩⟩, ⟨.polynomial 14, [91, 88, 7], ⟨14, true, (304503/1000000)⟩⟩, ⟨.polynomial 16, [90, 89, 7], ⟨15, true, (145977/500000)⟩⟩, ⟨.polynomial 39, [90, 86, 7], ⟨18, true, (295667/1000000)⟩⟩]
def state20 : List Endpoint := [⟨18, true, (295667/1000000)⟩, ⟨15, true, (145977/500000)⟩, ⟨14, true, (304503/1000000)⟩, ⟨38, true, (313883/1000000)⟩, ⟨47, true, (109083/1000000)⟩, ⟨37, true, (24533/250000)⟩, ⟨789, true, (129523/1000000)⟩, ⟨178, true, (68739/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [1], ⟨13, true, (145977/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [59, 82, 5, 25, 4, 83, 74], ⟨378, true, (122771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [59, 80, 87, 26, 96, 19, 68], ⟨467, true, (3221/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [60, 81, 88, 27, 24, 19, 67], ⟨479, true, (87267/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [59, 2, 89, 9, 60, 56], ⟨17, false, (577351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [60, 3, 90, 10, 7, 80, 73], ⟨147, true, (95831/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [61, 4, 91, 11, 26, 29, 67], ⟨579, true, (74269/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [60, 16, 98, 99, 92, 69, 14], ⟨678, true, (99267/1000000)⟩⟩]
def state21 : List Endpoint := [⟨678, true, (99267/1000000)⟩, ⟨579, true, (74269/500000)⟩, ⟨147, true, (95831/500000)⟩, ⟨17, false, (577351/1000000)⟩, ⟨479, true, (87267/500000)⟩, ⟨467, true, (3221/25000)⟩, ⟨378, true, (122771/1000000)⟩, ⟨13, true, (145977/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨678, true, (99267/1000000)⟩, ⟨579, true, (74269/500000)⟩, ⟨147, true, (95831/500000)⟩, ⟨17, false, (577351/1000000)⟩, ⟨479, true, (87267/500000)⟩, ⟨467, true, (3221/25000)⟩, ⟨378, true, (122771/1000000)⟩, ⟨13, true, (145977/500000)⟩, ⟨18, true, (295667/1000000)⟩, ⟨789, true, (129523/1000000)⟩, ⟨178, true, (68739/500000)⟩, ⟨89, true, (321621/1000000)⟩, ⟨59, true, (325289/1000000)⟩, ⟨49, true, (165131/500000)⟩, ⟨28, true, (314741/1000000)⟩, ⟨368, false, (576649/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 27, 28, 29, 30, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [3, 28, 56, 59, 13, 35, 4], ⟨469, true, (144351/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [4, 29, 57, 60, 13, 32, 2], ⟨569, true, (139363/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [5, 30, 58, 61, 13, 29, 11], ⟨689, true, (135709/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [18, 3, 9, 40, 68, 66, 17], ⟨27, true, (128761/1000000)⟩⟩, ⟨.polynomial 20, [16, 26], ⟨359, true, (651/5000)⟩⟩, ⟨.polynomial 21, [1, 58, 51], ⟨28, true, (314761/1000000)⟩⟩, ⟨.polynomial 23, [68, 60, 5], ⟨49, true, (330351/1000000)⟩⟩, ⟨.polynomial 24, [67, 61, 5], ⟨59, true, (325363/1000000)⟩⟩]
def state22 : List Endpoint := [⟨59, true, (325363/1000000)⟩, ⟨49, true, (330351/1000000)⟩, ⟨28, true, (314761/1000000)⟩, ⟨359, true, (651/5000)⟩, ⟨27, true, (128761/1000000)⟩, ⟨689, true, (135709/1000000)⟩, ⟨569, true, (139363/1000000)⟩, ⟨469, true, (144351/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 25, [63, 62, 5], ⟨89, true, (321709/1000000)⟩⟩, ⟨.polynomial 26, [58, 25, 11], ⟨124, true, (22273/50000)⟩⟩, ⟨.polynomial 27, [59, 57, 15], ⟨246, true, (7871/25000)⟩⟩, ⟨.polynomial 28, [60, 56, 15], ⟨249, true, (180267/500000)⟩⟩, ⟨.polynomial 29, [54, 49, 17], ⟨346, true, (7871/25000)⟩⟩, ⟨.polynomial 30, [51, 19, 23], ⟨138, true, (353249/1000000)⟩⟩, ⟨.polynomial 31, [51, 20, 14], ⟨368, true, (157519/500000)⟩⟩, ⟨.polynomial 41, [80, 1, 22, 65, 38], ⟨123, true, (104249/1000000)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (104249/1000000)⟩, ⟨368, true, (157519/500000)⟩, ⟨138, true, (353249/1000000)⟩, ⟨346, true, (7871/25000)⟩, ⟨249, true, (180267/500000)⟩, ⟨246, true, (7871/25000)⟩, ⟨124, true, (22273/50000)⟩, ⟨89, true, (321709/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 32, [60, 2, 57, 56, 34], ⟨358, true, (11851/125000)⟩⟩, ⟨.polynomial 33, [57, 2, 0, 56, 34], ⟨356, true, (206557/1000000)⟩⟩, ⟨.polynomial 8, [61, 72, 57, 11, 5, 75, 40], ⟨146, true, (23703/200000)⟩⟩, ⟨.polynomial 34, [59, 73, 58, 11, 1, 76, 41], ⟨156, true, (26491/250000)⟩⟩, ⟨.polynomial 35, [59, 11, 5, 77, 6, 74, 42], ⟨168, true, (54847/500000)⟩⟩, ⟨.polynomial 9, [79, 69, 74, 11, 29, 70, 47], ⟨178, true, (27499/200000)⟩⟩, ⟨.polynomial 10, [75, 10, 13, 71, 74, 70, 48], ⟨789, true, (64779/500000)⟩⟩, ⟨.polynomial 36, [30, 69, 61, 17, 81, 73, 42], ⟨37, true, (98139/1000000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (98139/1000000)⟩, ⟨789, true, (64779/500000)⟩, ⟨178, true, (27499/200000)⟩, ⟨168, true, (54847/500000)⟩, ⟨156, true, (26491/250000)⟩, ⟨146, true, (23703/200000)⟩, ⟨356, true, (206557/1000000)⟩, ⟨358, true, (11851/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 37, [57, 31, 77, 67, 85, 62, 41], ⟨47, true, (109089/1000000)⟩⟩, ⟨.polynomial 38, [1, 78, 31], ⟨38, true, (31391/100000)⟩⟩, ⟨.polynomial 14, [88, 85, 7], ⟨14, true, (60903/200000)⟩⟩, ⟨.polynomial 16, [87, 86, 7], ⟨15, true, (72991/250000)⟩⟩, ⟨.polynomial 39, [87, 83, 7], ⟨18, true, (147847/500000)⟩⟩, ⟨.polynomial 40, [1], ⟨13, true, (72991/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [56, 79, 5, 26, 4, 80, 71], ⟨378, true, (61387/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [56, 77, 84, 27, 93, 20, 65], ⟨467, true, (128843/1000000)⟩⟩]
def state25 : List Endpoint := [⟨467, true, (128843/1000000)⟩, ⟨378, true, (61387/500000)⟩, ⟨13, true, (72991/250000)⟩, ⟨18, true, (147847/500000)⟩, ⟨15, true, (72991/250000)⟩, ⟨14, true, (60903/200000)⟩, ⟨38, true, (31391/100000)⟩, ⟨47, true, (109089/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨467, true, (128843/1000000)⟩, ⟨378, true, (61387/500000)⟩, ⟨13, true, (72991/250000)⟩, ⟨18, true, (147847/500000)⟩, ⟨14, true, (60903/200000)⟩, ⟨37, true, (98139/1000000)⟩, ⟨789, true, (64779/500000)⟩, ⟨178, true, (27499/200000)⟩, ⟨156, true, (26491/250000)⟩, ⟨123, true, (104249/1000000)⟩, ⟨249, true, (180267/500000)⟩, ⟨89, true, (321709/1000000)⟩, ⟨59, true, (325363/1000000)⟩, ⟨49, true, (330351/1000000)⟩, ⟨28, true, (314761/1000000)⟩, ⟨359, true, (651/5000)⟩, ⟨27, true, (128761/1000000)⟩, ⟨368, false, (576649/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 5, 8, 9, 10, 12, 16, 20, 23, 24, 25, 26, 27, 28, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [27, 47, 53, 16, 13, 10, 34], ⟨479, true, (174577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [26, 2, 54, 6, 27, 23], ⟨17, false, (577347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [27, 3, 55, 7, 6, 47, 40], ⟨147, true, (95833/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [28, 4, 56, 8, 15, 18, 34], ⟨579, true, (74287/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [27, 12, 63, 64, 57, 36, 11], ⟨678, true, (99269/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [3, 35, 61, 64, 70, 14, 57], ⟨236, true, (23703/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [4, 36, 62, 65, 19, 43, 5], ⟨469, true, (144373/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [5, 37, 63, 66, 19, 40, 3], ⟨569, true, (139381/1000000)⟩⟩]
def state26 : List Endpoint := [⟨569, true, (139381/1000000)⟩, ⟨469, true, (144373/1000000)⟩, ⟨236, true, (23703/250000)⟩, ⟨678, true, (99269/1000000)⟩, ⟨579, true, (74287/500000)⟩, ⟨147, true, (95833/500000)⟩, ⟨17, false, (577347/1000000)⟩, ⟨479, true, (174577/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [6, 38, 64, 67, 19, 37, 14], ⟨689, true, (135729/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [26, 4, 10, 48, 74, 72, 23], ⟨27, true, (32191/250000)⟩⟩, ⟨.polynomial 20, [22, 34], ⟨359, true, (130229/1000000)⟩⟩, ⟨.polynomial 21, [1, 64, 58], ⟨28, true, (78691/250000)⟩⟩, ⟨.polynomial 23, [74, 66, 5], ⟨49, true, (330373/1000000)⟩⟩, ⟨.polynomial 24, [73, 67, 5], ⟨59, true, (325381/1000000)⟩⟩, ⟨.polynomial 25, [69, 68, 5], ⟨89, true, (321729/1000000)⟩⟩, ⟨.polynomial 26, [65, 33, 12], ⟨124, true, (55683/125000)⟩⟩]
def state27 : List Endpoint := [⟨124, true, (55683/125000)⟩, ⟨89, true, (321729/1000000)⟩, ⟨59, true, (325381/1000000)⟩, ⟨49, true, (330373/1000000)⟩, ⟨28, true, (78691/250000)⟩, ⟨359, true, (130229/1000000)⟩, ⟨27, true, (32191/250000)⟩, ⟨689, true, (135729/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 27, [66, 64, 16], ⟨246, true, (314843/1000000)⟩⟩, ⟨.polynomial 29, [61, 56, 17], ⟨346, true, (314843/1000000)⟩⟩, ⟨.polynomial 30, [58, 19, 25], ⟨138, true, (353269/1000000)⟩⟩, ⟨.polynomial 31, [58, 20, 14], ⟨368, true, (315043/1000000)⟩⟩, ⟨.polynomial 32, [66, 1, 63, 62, 40], ⟨358, true, (94811/1000000)⟩⟩, ⟨.polynomial 33, [63, 1, 0, 62, 40], ⟨356, true, (206561/1000000)⟩⟩, ⟨.polynomial 8, [67, 76, 63, 9, 4, 79, 46], ⟨146, true, (59259/500000)⟩⟩, ⟨.polynomial 34, [65, 77, 64, 9, 1, 80, 47], ⟨156, true, (105967/1000000)⟩⟩]
def state28 : List Endpoint := [⟨156, true, (105967/1000000)⟩, ⟨146, true, (59259/500000)⟩, ⟨356, true, (206561/1000000)⟩, ⟨358, true, (94811/1000000)⟩, ⟨368, true, (315043/1000000)⟩, ⟨138, true, (353269/1000000)⟩, ⟨346, true, (314843/1000000)⟩, ⟨246, true, (314843/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨156, true, (105967/1000000)⟩, ⟨146, true, (59259/500000)⟩, ⟨368, true, (315043/1000000)⟩, ⟨138, true, (353269/1000000)⟩, ⟨246, true, (314843/1000000)⟩, ⟨124, true, (55683/125000)⟩, ⟨89, true, (321729/1000000)⟩, ⟨59, true, (325381/1000000)⟩, ⟨28, true, (78691/250000)⟩, ⟨359, true, (130229/1000000)⟩, ⟨27, true, (32191/250000)⟩, ⟨236, true, (23703/250000)⟩, ⟨378, true, (61387/500000)⟩, ⟨13, true, (72991/250000)⟩, ⟨18, true, (147847/500000)⟩, ⟨127, true, (80399/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 4, 5, 7, 8, 9, 10, 12, 13, 14, 18, 25, 26, 27, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 35, [35, 6, 2, 50, 3, 47, 21], ⟨168, true, (109699/1000000)⟩⟩, ⟨.polynomial 9, [52, 43, 47, 6, 15, 44, 26], ⟨178, true, (137499/1000000)⟩⟩, ⟨.polynomial 36, [15, 43, 36, 10, 53, 46, 20], ⟨37, true, (98141/1000000)⟩⟩, ⟨.polynomial 37, [33, 16, 49, 42, 57, 37, 19], ⟨47, true, (10909/100000)⟩⟩, ⟨.polynomial 38, [1, 50, 16], ⟨38, true, (62783/200000)⟩⟩, ⟨.polynomial 14, [60, 57, 6], ⟨14, true, (152259/500000)⟩⟩, ⟨.polynomial 39, [58, 54, 5], ⟨18, true, (295699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [32, 50, 3, 17, 2, 51, 44], ⟨378, true, (4911/40000)⟩⟩]
def state29 : List Endpoint := [⟨378, true, (4911/40000)⟩, ⟨18, true, (295699/1000000)⟩, ⟨14, true, (152259/500000)⟩, ⟨38, true, (62783/200000)⟩, ⟨47, true, (10909/100000)⟩, ⟨37, true, (98141/1000000)⟩, ⟨178, true, (137499/1000000)⟩, ⟨168, true, (109699/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [32, 49, 54, 18, 63, 12, 39], ⟨467, true, (32211/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,1, false⟩, [31, 1, 55, 6, 32, 28], ⟨17, false, (115469/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [32, 2, 56, 7, 4, 49, 42], ⟨147, true, (191667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [33, 3, 57, 8, 18, 20, 38], ⟨579, true, (148583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [32, 12, 64, 65, 58, 40, 10], ⟨678, true, (9927/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [3, 39, 62, 65, 20, 42, 1], ⟨569, true, (27877/200000)⟩⟩, ⟨.polynomial 20, [21, 35], ⟨359, true, (32559/250000)⟩⟩, ⟨.polynomial 42, [12, 61, 7], ⟨38, true, (78479/250000)⟩⟩]
def state30 : List Endpoint := [⟨38, true, (78479/250000)⟩, ⟨359, true, (32559/250000)⟩, ⟨569, true, (27877/200000)⟩, ⟨678, true, (9927/100000)⟩, ⟨579, true, (148583/1000000)⟩, ⟨147, true, (191667/1000000)⟩, ⟨17, false, (115469/200000)⟩, ⟨467, true, (32211/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨38, true, (78479/250000)⟩, ⟨359, true, (32559/250000)⟩, ⟨569, true, (27877/200000)⟩, ⟨678, true, (9927/100000)⟩, ⟨147, true, (191667/1000000)⟩, ⟨17, false, (115469/200000)⟩, ⟨467, true, (32211/250000)⟩, ⟨378, true, (4911/40000)⟩, ⟨18, true, (295699/1000000)⟩, ⟨37, true, (98141/1000000)⟩, ⟨178, true, (137499/1000000)⟩, ⟨236, true, (23703/250000)⟩, ⟨127, true, (80399/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 5, 6, 7, 8, 9, 13, 14, 27, 31, 32, 33, 37, 38, 41, 42, 43, 45, 46, 49, 50, 51, 52, 53, 54, 56, 58, 59, 61, 62, 63, 65, 66, 67, 68, 69, 72, 73] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 24, [38, 33, 2], ⟨59, true, (65077/200000)⟩⟩, ⟨.polynomial 26, [31, 13, 5], ⟨124, true, (89093/200000)⟩⟩, ⟨.polynomial 29, [29, 24, 8], ⟨346, true, (78711/250000)⟩⟩, ⟨.polynomial 30, [26, 10, 13], ⟨138, true, (176637/500000)⟩⟩, ⟨.polynomial 31, [26, 11, 7], ⟨368, true, (63009/200000)⟩⟩, ⟨.polynomial 32, [33, 1, 31, 30, 19], ⟨358, true, (23703/250000)⟩⟩, ⟨.polynomial 33, [31, 1, 0, 30, 19], ⟨356, true, (103281/500000)⟩⟩, ⟨.polynomial 9, [43, 36, 39, 5, 15, 37, 24], ⟨178, true, (11/80)⟩⟩]
def state31 : List Endpoint := [⟨178, true, (11/80)⟩, ⟨356, true, (103281/500000)⟩, ⟨358, true, (23703/250000)⟩, ⟨368, true, (63009/200000)⟩, ⟨138, true, (176637/500000)⟩, ⟨346, true, (78711/250000)⟩, ⟨124, true, (89093/200000)⟩, ⟨59, true, (65077/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [24, 15, 40, 17, 7, 9, 27], ⟨579, true, (29717/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [14, 27, 43, 46, 8, 29, 0], ⟨569, true, (69693/500000)⟩⟩, ⟨.polynomial 20, [9, 25], ⟨359, true, (65119/500000)⟩⟩, ⟨.polynomial 24, [49, 44, 1], ⟨59, true, (162693/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [28, 19, 44, 21, 0, 1, 31], ⟨579, true, (74293/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [18, 31, 47, 50, 1, 33, 0], ⟨569, true, (139387/1000000)⟩⟩, ⟨.polynomial 24, [52, 47, 0], ⟨59, true, (325387/1000000)⟩⟩, ⟨.polynomial 34, [40, 48, 39, 0, 8, 50, 30], ⟨156, true, (6623/62500)⟩⟩]
def state32 : List Endpoint := [⟨156, true, (6623/62500)⟩, ⟨59, true, (325387/1000000)⟩, ⟨569, true, (139387/1000000)⟩, ⟨579, true, (74293/500000)⟩, ⟨59, true, (162693/500000)⟩, ⟨359, true, (65119/500000)⟩, ⟨569, true, (69693/500000)⟩, ⟨579, true, (29717/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨156, true, (6623/62500)⟩, ⟨59, true, (325387/1000000)⟩, ⟨178, true, (11/80)⟩, ⟨346, true, (78711/250000)⟩, ⟨38, true, (78479/250000)⟩, ⟨678, true, (9927/100000)⟩, ⟨236, true, (23703/250000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 8, 13, 16, 19, 27, 36, 37, 40, 42, 47, 48, 51, 52, 53, 54, 55, 56] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 16, [16, 15, 0], ⟨15, true, (4562/15625)⟩⟩, ⟨.polynomial 40, [0], ⟨13, true, (4562/15625)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (4562/15625)⟩, ⟨15, true, (4562/15625)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-4562/15625),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-325387/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-23703/250000),[])]
def factor5 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-279/1000),[])]
def factor7 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-11/80),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-78711/250000),[])]
def factor9 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
namespace CoordinateRelation13
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation13
def factor13 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation14
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation14
def factor14 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor15 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-78479/250000),[])]
def factor16 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-9927/100000),[])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
def factor25 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (4562/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((4562/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (325387/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((325387/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (23703/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((23703/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (11/80)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((11/80):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (78711/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((78711/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation13.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation13.rel.index facts true).getD [] = (CoordinateRelation13.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation13.rel.terms) hs (by decide +kernel) hr
    unfold factor13
    norm_num [CoordinateRelation13.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation14.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation14.rel.index facts true).getD [] = (CoordinateRelation14.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation14.rel.terms) hs (by decide +kernel) hr
    unfold factor14
    norm_num [CoordinateRelation14.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨38, true, (78479/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((78479/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (9927/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((9927/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((25137/200000),(456333/1000000)), ((62113/500000),(569447/1000000)), ((265701/500000),(172801/200000)), ((424767/1000000),(172801/200000)), ((265701/500000),(172801/200000)), ((285009/500000),(174863/200000)), ((124081/1000000),(405119/1000000)), ((357809/1000000),(160373/250000)), ((372243/1000000),(172801/200000)), ((25137/200000),(509487/1000000)), ((737203/1000000),1), ((5711/31250),(31657/55000)), ((62113/500000),(3957/8000)), ((73487/100000),1)]

def box0 : Box := [((31/251),(271693/500000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((247371/500000),(220/251)), ((228307/500000),(220/251)), ((31/251),(220/251)), ((62957/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(252629/500000)), ((319643/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(271693/500000)⟩, ⟨0,5,true,(228307/500000)⟩, ⟨1,4,true,(247371/500000)⟩, ⟨1,12,false,(252629/500000)⟩, ⟨1,13,true,(77281/125000)⟩, ⟨2,10,true,(611627/1000000)⟩, ⟨3,13,true,(319643/500000)⟩, ⟨4,7,true,(62957/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(232729/500000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((247371/500000),(220/251)), ((228307/500000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((31/251),(251/400)), ((611627/1000000),1), ((31/251),(31657/55000)), ((31/251),(252629/500000)), ((319643/500000),1)]
def cutGroup1 : List Cut := [⟨5,6,false,(161119/250000)⟩, ⟨5,7,false,(161721/250000)⟩, ⟨6,8,true,(370523/1000000)⟩, ⟨7,9,false,(251/400)⟩, ⟨8,6,false,(304219/500000)⟩, ⟨9,0,false,(232729/500000)⟩, ⟨9,6,false,(208637/500000)⟩, ⟨9,7,true,(88279/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(232729/500000)), ((31/251),(31657/55000)), ((529671/1000000),(866599/1000000)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(220/251)), ((31/251),(208637/500000)), ((88279/250000),(161721/250000)), ((370523/1000000),(220/251)), ((31/251),(309651/500000)), ((611627/1000000),1), ((22419/125000),(31657/55000)), ((31/251),(252629/500000)), ((653177/1000000),1)]
def cutGroup2 : List Cut := [⟨10,9,false,(309651/500000)⟩, ⟨11,2,true,(247371/500000)⟩, ⟨12,5,true,(22613/40000)⟩, ⟨13,2,true,(529671/1000000)⟩, ⟨14,4,true,(529671/1000000)⟩, ⟨14,13,true,(653177/1000000)⟩, ⟨15,11,true,(22419/125000)⟩, ⟨2,2,false,(866599/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(231203/500000)), ((31/251),(31657/55000)), ((529671/1000000),(866599/1000000)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((22613/40000),(220/251)), ((31/251),(82273/200000)), ((88279/250000),(322131/500000)), ((370523/1000000),(866599/1000000)), ((3911/31250),(511649/1000000)), ((45751/62500),1), ((22419/125000),(31657/55000)), ((31/251),(252629/500000)), ((732679/1000000),1)]
def cutGroup3 : List Cut := [⟨2,10,true,(45751/62500)⟩, ⟨3,13,true,(732679/1000000)⟩, ⟨5,6,false,(82273/200000)⟩, ⟨5,7,false,(322131/500000)⟩, ⟨16,9,true,(3911/31250)⟩, ⟨17,8,false,(866599/1000000)⟩, ⟨18,9,false,(511649/1000000)⟩, ⟨9,0,false,(231203/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((3911/31250),(231203/500000)), ((2481/20000),(35671/62500)), ((529671/1000000),(866599/1000000)), ((23343/55000),(866599/1000000)), ((529671/1000000),(866599/1000000)), ((22613/40000),(27339/31250)), ((31/251),(82273/200000)), ((88279/250000),(322131/500000)), ((370523/1000000),(866599/1000000)), ((3911/31250),(511649/1000000)), ((45751/62500),1), ((22419/125000),(31657/55000)), ((2481/20000),(252629/500000)), ((732679/1000000),1)]
def cutGroup4 : List Cut := [⟨11,4,false,(866599/1000000)⟩, ⟨19,0,true,(3911/31250)⟩, ⟨20,3,false,(27339/31250)⟩, ⟨21,5,false,(27339/31250)⟩, ⟨22,12,true,(2481/20000)⟩, ⟨23,1,true,(2481/20000)⟩, ⟨24,3,false,(866599/1000000)⟩, ⟨25,1,false,(35671/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31311/250000),(231203/500000)), ((24813/200000),(35671/62500)), ((265489/500000),(866599/1000000)), ((424681/1000000),(866599/1000000)), ((265489/500000),(866599/1000000)), ((22613/40000),(27339/31250)), ((31/251),(82273/200000)), ((88279/250000),(322131/500000)), ((370523/1000000),(866599/1000000)), ((3911/31250),(511649/1000000)), ((45751/62500),1), ((5711/31250),(31657/55000)), ((24813/200000),(3957/8000)), ((732679/1000000),1)]
def cutGroup5 : List Cut := [⟨25,3,true,(424681/1000000)⟩, ⟨13,2,true,(265489/500000)⟩, ⟨14,4,true,(265489/500000)⟩, ⟨26,0,true,(31311/250000)⟩, ⟨27,1,true,(24813/200000)⟩, ⟨15,11,true,(5711/31250)⟩, ⟨1,12,false,(3957/8000)⟩, ⟨28,12,true,(24813/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31311/250000),(231203/500000)), ((24813/200000),(35671/62500)), ((265489/500000),(172801/200000)), ((424681/1000000),(866599/1000000)), ((265489/500000),(866599/1000000)), ((22613/40000),(437377/500000)), ((124081/1000000),(408913/1000000)), ((88279/250000),(160373/250000)), ((370523/1000000),(866599/1000000)), ((25137/200000),(511649/1000000)), ((737203/1000000),1), ((5711/31250),(31657/55000)), ((24813/200000),(3957/8000)), ((73487/100000),1)]
def cutGroup6 : List Cut := [⟨2,2,false,(172801/200000)⟩, ⟨2,10,true,(737203/1000000)⟩, ⟨3,5,false,(437377/500000)⟩, ⟨3,13,true,(73487/100000)⟩, ⟨29,6,true,(124081/1000000)⟩, ⟨5,6,false,(408913/1000000)⟩, ⟨5,7,false,(160373/250000)⟩, ⟨16,9,true,(25137/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((25137/200000),(456333/1000000)), ((24813/200000),(35671/62500)), ((265489/500000),(172801/200000)), ((424681/1000000),(866599/1000000)), ((265489/500000),(172801/200000)), ((22613/40000),(437377/500000)), ((124081/1000000),(405119/1000000)), ((357809/1000000),(160373/250000)), ((372243/1000000),(172801/200000)), ((25137/200000),(509487/1000000)), ((737203/1000000),1), ((5711/31250),(31657/55000)), ((24813/200000),(3957/8000)), ((73487/100000),1)]
def cutGroup7 : List Cut := [⟨17,8,false,(172801/200000)⟩, ⟨6,8,true,(372243/1000000)⟩, ⟨18,9,false,(509487/1000000)⟩, ⟨9,0,false,(456333/1000000)⟩, ⟨9,6,false,(405119/1000000)⟩, ⟨9,7,true,(357809/1000000)⟩, ⟨11,4,false,(172801/200000)⟩, ⟨19,0,true,(25137/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((25137/200000),(456333/1000000)), ((62113/500000),(569447/1000000)), ((265701/500000),(172801/200000)), ((424767/1000000),(172801/200000)), ((265489/500000),(172801/200000)), ((285009/500000),(174863/200000)), ((124081/1000000),(405119/1000000)), ((357809/1000000),(160373/250000)), ((372243/1000000),(172801/200000)), ((25137/200000),(509487/1000000)), ((737203/1000000),1), ((5711/31250),(31657/55000)), ((62113/500000),(3957/8000)), ((73487/100000),1)]
def cutGroup8 : List Cut := [⟨21,5,false,(174863/200000)⟩, ⟨22,12,true,(62113/500000)⟩, ⟨23,1,true,(62113/500000)⟩, ⟨12,5,true,(285009/500000)⟩, ⟨24,3,false,(172801/200000)⟩, ⟨25,1,false,(569447/1000000)⟩, ⟨25,3,true,(424767/1000000)⟩, ⟨13,2,true,(265701/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨14,4,true,(265701/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hAFP hAEQ hAPS hAQR hBEQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  exact coordinate_bounds p hs hstate33


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (6,4,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,5) false, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((1229841693/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,5,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-7385357541/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-70666862701/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-634169621123/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-126283/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((12993318051/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,1,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((5327737407/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((6404623159/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,7,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-623306522299/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht17 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (9,2,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨368, false, (367845795611/687500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (234299/500000)⟩, ⟨345, false, (234299/500000)⟩, ⟨128, false, (920925028931/1100000000000)⟩, ⟨246, false, (330497377953/500000000000)⟩, ⟨18, false, (74863/100000)⟩, ⟨59, false, (129359975277/200000000000)⟩, ⟨15, false, (12936401263/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (8175794747/10000000000)⟩, ⟨38, false, (1230602065337/2200000000000)⟩, ⟨13, false, (12936401263/20000000000)⟩, ⟨34, false, (20214091159/25000000000)⟩, ⟨28, false, (5766627699439/11000000000000)⟩, ⟨12, false, (42630510761/100000000000)⟩, ⟨24, false, (86060074673/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (553086092547/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (6558187731/50000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (265701/500000)⟩, ⟨349, true, (25683908011/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (88904081949/200000000000)⟩, ⟨345, true, (27199/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (64710690277/200000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (487305253803/1000000000000)⟩, ⟨245, true, (17605341521/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (281417994607/1100000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (4785908841/25000000000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (265701/500000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,6,8) false (367845795611/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 8 false
              [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((367845795611/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (234299/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((234299/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (234299/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((234299/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (920925028931/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((920925028931/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (330497377953/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((330497377953/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (74863/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((74863/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (129359975277/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((129359975277/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (12936401263/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((12936401263/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (8175794747/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((8175794747/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (1230602065337/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((1230602065337/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (12936401263/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((12936401263/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (20214091159/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((20214091159/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (5766627699439/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((5766627699439/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (42630510761/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((42630510761/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (86060074673/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((86060074673/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (553086092547/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-553086092547/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (6558187731/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-6558187731/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (265701/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-265701/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (25683908011/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-25683908011/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (88904081949/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-88904081949/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (27199/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-27199/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (64710690277/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-64710690277/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (487305253803/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-487305253803/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (17605341521/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-17605341521/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (281417994607/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-281417994607/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (4785908841/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-4785908841/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (265701/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-265701/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(-1,[134, 78]), (-1,[148, 37]), (1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 1 7 8
def clause : Clause := [[(-1,[17, 248]), (1,[178, 24]), (-1,[78, 124]), (-1,[18, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 0 7 8 9
def clause : Clause := [[(-1,[78, 249]), (1,[789, 24]), (-1,[89, 247]), (-1,[79, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (1,[689, 13]), (-1,[89, 136]), (-1,[69, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(1,[34, 578]), (-1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (43681/40000)
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := earSupportTerms (9,5,4,3,0) false (58081/40000)
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(1,[47, 138]), (-1,[478, 13]), (-1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 0 5 4 8 3 false (437/1000) (38/125) (38/125) (43681/40000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (437/1000) (4785908841/25000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,5,4) false (4785908841/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 4 true
              [(1,[3, 4]), (-1,[0, 4]), (-1,[]), (1,[0])] ((-4785908841/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 5 4 3 0 false (38/125) (46/125) (533/1000) (58081/40000) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (46/125) (27199/200000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,3) false (27199/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 4 3 true
              [(-1,[]), (-1,[2, 3]), (1,[3, 4]), (1,[2])] ((-27199/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,3,0) false (533/1000) (71154443241/250000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,3,0) false (71154443241/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 3 0 true
              [(1,[0, 2]), (-1,[2, 3]), (-1,[0])] ((-71154443241/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 63, 60], ⟨156, false, (460821/1000000)⟩⟩, ⟨.polynomial 1, [71, 55, 68, 64, 8], ⟨36, true, (116523/1000000)⟩⟩, ⟨.polynomial 2, [72, 39, 70, 42, 15], ⟨358, true, (108047/1000000)⟩⟩, ⟨.polynomial 3, [38, 33, 0, 37, 4], ⟨356, true, (114717/500000)⟩⟩, ⟨.polynomial 4, [43, 31, 41, 32, 7], ⟨148, true, (28563/250000)⟩⟩, ⟨.polynomial 5, [75, 31, 66, 45, 14], ⟨359, true, (126613/1000000)⟩⟩, ⟨.polynomial 6, [41, 24, 40, 27, 5], ⟨139, true, (31503/250000)⟩⟩, ⟨.polynomial 7, [75, 34, 69, 44, 9], ⟨48, true, (21229/200000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (21229/200000)⟩, ⟨139, true, (31503/250000)⟩, ⟨359, true, (126613/1000000)⟩, ⟨148, true, (28563/250000)⟩, ⟨356, true, (114717/500000)⟩, ⟨358, true, (108047/1000000)⟩, ⟨36, true, (116523/1000000)⟩, ⟨156, false, (460821/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [42, 69, 26, 78, 1, 71, 16], ⟨369, true, (134637/1000000)⟩⟩, ⟨.polynomial 9, [48, 62, 4, 78, 46, 68, 10], ⟨47, true, (112917/1000000)⟩⟩, ⟨.polynomial 10, [49, 64, 44, 74, 48, 67, 20], ⟨146, true, (114037/1000000)⟩⟩, ⟨.polynomial 11, [46, 65, 45, 72, 7, 68, 21], ⟨156, true, (118281/1000000)⟩⟩, ⟨.polynomial 12, [46, 63, 42, 69, 44, 66, 22], ⟨168, true, (95209/1000000)⟩⟩, ⟨.polynomial 13, [72, 58, 66, 60, 71, 59, 29], ⟨178, true, (141199/1000000)⟩⟩, ⟨.polynomial 14, [67, 58, 65, 60, 66, 59, 30], ⟨789, true, (2977/25000)⟩⟩, ⟨.polynomial 15, [80, 8, 69, 54, 79, 49, 27], ⟨469, true, (61073/500000)⟩⟩]
def state1 : List Endpoint := [⟨469, true, (61073/500000)⟩, ⟨789, true, (2977/25000)⟩, ⟨178, true, (141199/1000000)⟩, ⟨168, true, (95209/1000000)⟩, ⟨156, true, (118281/1000000)⟩, ⟨146, true, (114037/1000000)⟩, ⟨47, true, (112917/1000000)⟩, ⟨369, true, (134637/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [79, 9, 70, 51, 77, 50, 28], ⟨569, true, (134637/1000000)⟩⟩, ⟨.polynomial 17, [72, 10, 68, 51, 71, 49, 29], ⟨689, true, (98347/1000000)⟩⟩, ⟨.polynomial 18, [58, 71, 84, 47, 88, 42, 31], ⟨578, true, (98781/1000000)⟩⟩, ⟨.polynomial 19, [17, 73, 10], ⟨39, true, (2151/6250)⟩⟩, ⟨.polynomial 20, [85, 80, 9], ⟨14, true, (300037/1000000)⟩⟩, ⟨.polynomial 21, [86, 75, 5], ⟨49, true, (154073/500000)⟩⟩, ⟨.polynomial 22, [85, 82, 10], ⟨15, true, (304281/1000000)⟩⟩, ⟨.polynomial 23, [86, 77, 6], ⟨59, true, (320637/1000000)⟩⟩]
def state2 : List Endpoint := [⟨59, true, (320637/1000000)⟩, ⟨15, true, (304281/1000000)⟩, ⟨49, true, (154073/500000)⟩, ⟨14, true, (300037/1000000)⟩, ⟨39, true, (2151/6250)⟩, ⟨578, true, (98781/1000000)⟩, ⟨689, true, (98347/1000000)⟩, ⟨569, true, (134637/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [84, 79, 11], ⟨18, true, (281209/1000000)⟩⟩, ⟨.polynomial 25, [80, 79, 7], ⟨89, true, (284347/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [42, 72, 16, 98, 94, 75, 63], ⟨378, true, (29531/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,1, false⟩, [41, 69, 80, 99, 42, 33], ⟨17, false, (558643/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [42, 70, 81, 100, 94, 76, 55], ⟨457, true, (31299/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [43, 71, 82, 101, 8, 76, 24], ⟨147, true, (213389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [44, 72, 83, 102, 8, 74, 53], ⟨479, true, (172067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [43, 65, 91, 29, 9, 67, 56], ⟨469, true, (14749/100000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (14749/100000)⟩, ⟨479, true, (172067/1000000)⟩, ⟨147, true, (213389/1000000)⟩, ⟨457, true, (31299/250000)⟩, ⟨17, false, (558643/1000000)⟩, ⟨378, true, (29531/250000)⟩, ⟨89, true, (284347/1000000)⟩, ⟨18, true, (281209/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [44, 66, 92, 30, 9, 67], ⟨156, true, (60077/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [44, 6, 86, 102, 9, 27, 53], ⟨579, true, (146659/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [42, 1, 94, 97, 24, 5, 4], ⟨467, true, (16141/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [43, 2, 95, 98, 88, 16, 21], ⟨678, true, (100761/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [43, 19, 90, 99, 106, 16], ⟨36, true, (31473/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [44, 20, 91, 100, 45, 58], ⟨156, false, (447443/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,8, true⟩, [10, 57, 94, 98, 30, 33, 62], ⟨468, true, (49363/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [11, 58, 95, 99, 15, 60, 5], ⟨569, true, (34957/250000)⟩⟩]
def state4 : List Endpoint := [⟨569, true, (34957/250000)⟩, ⟨468, true, (49363/500000)⟩, ⟨156, false, (447443/1000000)⟩, ⟨36, true, (31473/250000)⟩, ⟨678, true, (100761/1000000)⟩, ⟨467, true, (16141/125000)⟩, ⟨579, true, (146659/1000000)⟩, ⟨156, true, (60077/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨569, true, (34957/250000)⟩, ⟨468, true, (49363/500000)⟩, ⟨156, false, (447443/1000000)⟩, ⟨36, true, (31473/250000)⟩, ⟨678, true, (100761/1000000)⟩, ⟨467, true, (16141/125000)⟩, ⟨469, true, (14749/100000)⟩, ⟨479, true, (172067/1000000)⟩, ⟨17, false, (558643/1000000)⟩, ⟨89, true, (284347/1000000)⟩, ⟨18, true, (281209/1000000)⟩, ⟨59, true, (320637/1000000)⟩, ⟨789, true, (2977/25000)⟩, ⟨178, true, (141199/1000000)⟩, ⟨369, true, (134637/1000000)⟩, ⟨368, false, (367845795611/687500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (234299/500000)⟩, ⟨128, false, (920925028931/1100000000000)⟩, ⟨246, false, (330497377953/500000000000)⟩, ⟨59, false, (129359975277/200000000000)⟩, ⟨15, false, (12936401263/20000000000)⟩, ⟨39, false, (8175794747/10000000000)⟩, ⟨38, false, (1230602065337/2200000000000)⟩, ⟨13, false, (12936401263/20000000000)⟩, ⟨34, false, (20214091159/25000000000)⟩, ⟨28, false, (5766627699439/11000000000000)⟩, ⟨24, false, (86060074673/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (553086092547/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (265701/500000)⟩, ⟨349, true, (25683908011/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (88904081949/200000000000)⟩, ⟨345, true, (27199/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (487305253803/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (4785908841/25000000000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (265701/500000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 8, 9, 12, 14, 15, 16, 25, 26, 31, 40, 41, 42, 44, 45, 47, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 89, 90, 92, 93, 94, 95, 96, 97, 99, 100, 103, 105, 106, 109, 110, 111, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [8, 30, 59, 62, 9, 28, 12], ⟨689, true, (32299/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [20, 6, 50, 52, 54, 45, 39], ⟨378, true, (119169/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [17, 6, 0, 41, 72, 71, 70], ⟨27, true, (125329/1000000)⟩⟩, ⟨.polynomial 26, [70, 26], ⟨58, true, (259203/1000000)⟩⟩, ⟨.polynomial 27, [15, 26], ⟨359, true, (70049/500000)⟩⟩, ⟨.polynomial 28, [2, 61, 53], ⟨28, true, (311329/1000000)⟩⟩, ⟨.polynomial 29, [9, 68, 47], ⟨13, true, (77973/250000)⟩⟩, ⟨.polynomial 30, [73, 63, 5], ⟨38, true, (305169/1000000)⟩⟩]
def state5 : List Endpoint := [⟨38, true, (305169/1000000)⟩, ⟨13, true, (77973/250000)⟩, ⟨28, true, (311329/1000000)⟩, ⟨359, true, (70049/500000)⟩, ⟨58, true, (259203/1000000)⟩, ⟨27, true, (125329/1000000)⟩, ⟨378, true, (119169/1000000)⟩, ⟨689, true, (32299/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [11, 65, 22], ⟨39, true, (353529/1000000)⟩⟩, ⟨.polynomial 32, [73, 66, 15], ⟨49, true, (33349/100000)⟩⟩, ⟨.polynomial 33, [73, 67, 10], ⟨59, true, (81457/250000)⟩⟩, ⟨.polynomial 34, [69, 68, 10], ⟨89, true, (78799/250000)⟩⟩, ⟨.polynomial 35, [63, 61, 17], ⟨246, true, (39391/125000)⟩⟩, ⟨.polynomial 36, [64, 60, 20], ⟨249, true, (358067/1000000)⟩⟩, ⟨.polynomial 37, [54, 12, 27], ⟨138, true, (44171/125000)⟩⟩, ⟨.polynomial 38, [54, 13, 19], ⟨368, true, (31293/100000)⟩⟩]
def state6 : List Endpoint := [⟨368, true, (31293/100000)⟩, ⟨138, true, (44171/125000)⟩, ⟨249, true, (358067/1000000)⟩, ⟨246, true, (39391/125000)⟩, ⟨89, true, (78799/250000)⟩, ⟨59, true, (81457/250000)⟩, ⟨49, true, (33349/100000)⟩, ⟨39, true, (353529/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 1, [83, 73, 7, 79, 36], ⟨36, true, (127239/1000000)⟩⟩, ⟨.polynomial 2, [84, 61, 9, 63, 42], ⟨358, true, (1757/15625)⟩⟩, ⟨.polynomial 3, [60, 2, 0, 59, 34], ⟨356, true, (128079/500000)⟩⟩, ⟨.polynomial 6, [61, 48, 60, 51, 21], ⟨139, true, (6489/50000)⟩⟩, ⟨.polynomial 7, [12, 57, 16, 64, 37], ⟨48, true, (112007/1000000)⟩⟩, ⟨.polynomial 39, [65, 54, 6, 58, 38], ⟨148, true, (4801/40000)⟩⟩, ⟨.polynomial 8, [63, 11, 51, 89, 2, 85, 43], ⟨369, true, (17739/125000)⟩⟩, ⟨.polynomial 11, [65, 80, 64, 12, 4, 83, 45], ⟨156, true, (15831/125000)⟩⟩]
def state7 : List Endpoint := [⟨156, true, (15831/125000)⟩, ⟨369, true, (17739/125000)⟩, ⟨148, true, (4801/40000)⟩, ⟨48, true, (112007/1000000)⟩, ⟨139, true, (6489/50000)⟩, ⟨356, true, (128079/500000)⟩, ⟨358, true, (1757/15625)⟩, ⟨36, true, (127239/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 12, [65, 12, 8, 84, 9, 81, 46], ⟨168, true, (22329/200000)⟩⟩, ⟨.polynomial 13, [86, 75, 81, 77, 35, 76, 52], ⟨178, true, (70749/500000)⟩⟩, ⟨.polynomial 14, [82, 12, 14, 77, 81, 76, 53], ⟨789, true, (128631/1000000)⟩⟩, ⟨.polynomial 40, [20, 75, 67, 21, 88, 80, 45], ⟨37, true, (50111/500000)⟩⟩, ⟨.polynomial 41, [63, 21, 84, 73, 7, 68, 44], ⟨47, true, (117047/1000000)⟩⟩, ⟨.polynomial 16, [92, 9, 86, 71, 18, 70, 53], ⟨569, true, (17739/125000)⟩⟩, ⟨.polynomial 18, [76, 86, 95, 28, 97, 65, 55], ⟨578, true, (104977/1000000)⟩⟩, ⟨.polynomial 19, [14, 88, 8], ⟨39, true, (362151/1000000)⟩⟩]
def state8 : List Endpoint := [⟨39, true, (362151/1000000)⟩, ⟨578, true, (104977/1000000)⟩, ⟨569, true, (17739/125000)⟩, ⟨47, true, (117047/1000000)⟩, ⟨37, true, (50111/500000)⟩, ⟨789, true, (128631/1000000)⟩, ⟨178, true, (70749/500000)⟩, ⟨168, true, (22329/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [4, 88, 30], ⟨38, true, (312391/1000000)⟩⟩, ⟨.polynomial 23, [96, 90, 3], ⟨59, true, (40989/125000)⟩⟩, ⟨.polynomial 24, [96, 92, 9], ⟨18, true, (59529/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [62, 86, 6, 32, 2, 88, 79], ⟨378, true, (24527/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [62, 84, 92, 33, 100, 23, 37], ⟨467, true, (66887/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [63, 85, 93, 34, 27, 23, 71], ⟨479, true, (36537/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [62, 79, 100, 21, 17, 82, 16], ⟨468, true, (101049/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [63, 80, 101, 22, 29, 82, 75], ⟨469, true, (75567/500000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (75567/500000)⟩, ⟨468, true, (101049/1000000)⟩, ⟨479, true, (36537/200000)⟩, ⟨467, true, (66887/500000)⟩, ⟨378, true, (24527/200000)⟩, ⟨18, true, (59529/200000)⟩, ⟨59, true, (40989/125000)⟩, ⟨38, true, (312391/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨469, true, (75567/500000)⟩, ⟨468, true, (101049/1000000)⟩, ⟨479, true, (36537/200000)⟩, ⟨467, true, (66887/500000)⟩, ⟨378, true, (24527/200000)⟩, ⟨18, true, (59529/200000)⟩, ⟨59, true, (40989/125000)⟩, ⟨39, true, (362151/1000000)⟩, ⟨578, true, (104977/1000000)⟩, ⟨569, true, (17739/125000)⟩, ⟨37, true, (50111/500000)⟩, ⟨789, true, (128631/1000000)⟩, ⟨178, true, (70749/500000)⟩, ⟨156, true, (15831/125000)⟩, ⟨369, true, (17739/125000)⟩, ⟨139, true, (6489/50000)⟩, ⟨368, true, (31293/100000)⟩, ⟨89, true, (78799/250000)⟩, ⟨28, true, (311329/1000000)⟩, ⟨359, true, (70049/500000)⟩, ⟨58, true, (259203/1000000)⟩, ⟨17, false, (558643/1000000)⟩, ⟨368, false, (367845795611/687500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (234299/500000)⟩, ⟨128, false, (920925028931/1100000000000)⟩, ⟨246, false, (330497377953/500000000000)⟩, ⟨59, false, (129359975277/200000000000)⟩, ⟨15, false, (12936401263/20000000000)⟩, ⟨39, false, (8175794747/10000000000)⟩, ⟨38, false, (1230602065337/2200000000000)⟩, ⟨13, false, (12936401263/20000000000)⟩, ⟨34, false, (20214091159/25000000000)⟩, ⟨28, false, (5766627699439/11000000000000)⟩, ⟨24, false, (86060074673/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (553086092547/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (265701/500000)⟩, ⟨349, true, (25683908011/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (27199/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (487305253803/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (4785908841/25000000000)⟩, ⟨35, true, (265701/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 20, 24, 28, 34, 35, 36, 48, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [30, 4, 61, 10, 6, 19, 38], ⟨579, true, (38083/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [29, 14, 68, 69, 62, 9, 13], ⟨678, true, (20339/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [29, 11, 64, 70, 73, 9], ⟨36, true, (128479/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [24, 40, 67, 70, 9, 42, 2], ⟨569, true, (4437/31250)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [25, 41, 68, 71, 21, 39, 15], ⟨689, true, (135921/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [31, 8, 59, 61, 63, 55, 21], ⟨378, true, (123943/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [28, 4, 0, 51, 79, 78, 24], ⟨27, true, (130949/1000000)⟩⟩, ⟨.polynomial 27, [13, 36], ⟨359, true, (143277/1000000)⟩⟩]
def state10 : List Endpoint := [⟨359, true, (143277/1000000)⟩, ⟨27, true, (130949/1000000)⟩, ⟨378, true, (123943/1000000)⟩, ⟨689, true, (135921/1000000)⟩, ⟨569, true, (4437/31250)⟩, ⟨36, true, (128479/1000000)⟩, ⟨678, true, (20339/200000)⟩, ⟨579, true, (38083/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 28, [1, 69, 61], ⟨28, true, (316949/1000000)⟩⟩, ⟨.polynomial 29, [6, 76, 56], ⟨13, true, (314479/1000000)⟩⟩, ⟨.polynomial 30, [20, 71, 4], ⟨38, true, (63433/200000)⟩⟩, ⟨.polynomial 31, [8, 73, 25], ⟨39, true, (363391/1000000)⟩⟩, ⟨.polynomial 32, [81, 74, 12], ⟨49, true, (168567/500000)⟩⟩, ⟨.polynomial 33, [81, 75, 9], ⟨59, true, (20499/62500)⟩⟩, ⟨.polynomial 34, [77, 76, 9], ⟨89, true, (321921/1000000)⟩⟩, ⟨.polynomial 35, [71, 69, 18], ⟨246, true, (159887/500000)⟩⟩]
def state11 : List Endpoint := [⟨246, true, (159887/500000)⟩, ⟨89, true, (321921/1000000)⟩, ⟨59, true, (20499/62500)⟩, ⟨49, true, (168567/500000)⟩, ⟨39, true, (363391/1000000)⟩, ⟨38, true, (63433/200000)⟩, ⟨13, true, (314479/1000000)⟩, ⟨28, true, (316949/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 36, [72, 68, 18], ⟨249, true, (73737/200000)⟩⟩, ⟨.polynomial 37, [63, 11, 29], ⟨138, true, (358441/1000000)⟩⟩, ⟨.polynomial 38, [63, 12, 16], ⟨368, true, (159319/500000)⟩⟩, ⟨.polynomial 1, [90, 81, 7, 87, 46], ⟨36, true, (128657/1000000)⟩⟩, ⟨.polynomial 2, [91, 70, 9, 71, 52], ⟨358, true, (57233/500000)⟩⟩, ⟨.polynomial 3, [69, 2, 0, 68, 44], ⟨356, true, (130413/500000)⟩⟩, ⟨.polynomial 7, [11, 66, 42, 72, 46], ⟨48, true, (28597/250000)⟩⟩, ⟨.polynomial 39, [73, 63, 5, 67, 47], ⟨148, true, (15129/125000)⟩⟩]
def state12 : List Endpoint := [⟨148, true, (15129/125000)⟩, ⟨48, true, (28597/250000)⟩, ⟨356, true, (130413/500000)⟩, ⟨358, true, (57233/500000)⟩, ⟨36, true, (128657/1000000)⟩, ⟨368, true, (159319/500000)⟩, ⟨138, true, (358441/1000000)⟩, ⟨249, true, (73737/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [71, 10, 60, 95, 39, 92, 52], ⟨369, true, (71111/500000)⟩⟩, ⟨.polynomial 11, [73, 87, 72, 11, 3, 90, 54], ⟨156, true, (1991/15625)⟩⟩, ⟨.polynomial 12, [73, 11, 7, 91, 8, 88, 55], ⟨168, true, (28409/250000)⟩⟩, ⟨.polynomial 13, [93, 82, 88, 84, 32, 83, 61], ⟨178, true, (71859/500000)⟩⟩, ⟨.polynomial 14, [89, 11, 13, 84, 88, 83, 62], ⟨789, true, (65487/500000)⟩⟩, ⟨.polynomial 40, [19, 82, 75, 20, 95, 87, 54], ⟨37, true, (101133/1000000)⟩⟩, ⟨.polynomial 16, [98, 45, 92, 78, 16, 77, 61], ⟨569, true, (71111/500000)⟩⟩, ⟨.polynomial 18, [82, 92, 101, 25, 102, 73, 63], ⟨578, true, (26527/250000)⟩⟩]
def state13 : List Endpoint := [⟨578, true, (26527/250000)⟩, ⟨569, true, (71111/500000)⟩, ⟨37, true, (101133/1000000)⟩, ⟨789, true, (65487/500000)⟩, ⟨178, true, (71859/500000)⟩, ⟨168, true, (28409/250000)⟩, ⟨156, true, (1991/15625)⟩, ⟨369, true, (71111/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 19, [12, 94, 7], ⟨39, true, (363879/1000000)⟩⟩, ⟨.polynomial 23, [101, 95, 2], ⟨59, true, (164111/500000)⟩⟩, ⟨.polynomial 24, [101, 97, 7], ⟨18, true, (74909/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [68, 88, 96, 28, 104, 19, 36], ⟨467, true, (3381/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [69, 89, 97, 29, 23, 19, 77], ⟨479, true, (37043/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [68, 84, 104, 17, 14, 87, 13], ⟨468, true, (2033/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [69, 85, 105, 18, 25, 87, 81], ⟨469, true, (75829/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [69, 33, 100, 9, 5, 31, 77], ⟨579, true, (153479/1000000)⟩⟩]
def state14 : List Endpoint := [⟨579, true, (153479/1000000)⟩, ⟨469, true, (75829/500000)⟩, ⟨468, true, (2033/20000)⟩, ⟨479, true, (37043/200000)⟩, ⟨467, true, (3381/25000)⟩, ⟨18, true, (74909/250000)⟩, ⟨59, true, (164111/500000)⟩, ⟨39, true, (363879/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨579, true, (153479/1000000)⟩, ⟨469, true, (75829/500000)⟩, ⟨468, true, (2033/20000)⟩, ⟨479, true, (37043/200000)⟩, ⟨467, true, (3381/25000)⟩, ⟨18, true, (74909/250000)⟩, ⟨59, true, (164111/500000)⟩, ⟨39, true, (363879/1000000)⟩, ⟨578, true, (26527/250000)⟩, ⟨569, true, (71111/500000)⟩, ⟨37, true, (101133/1000000)⟩, ⟨789, true, (65487/500000)⟩, ⟨178, true, (71859/500000)⟩, ⟨156, true, (1991/15625)⟩, ⟨369, true, (71111/500000)⟩, ⟨368, true, (159319/500000)⟩, ⟨89, true, (321921/1000000)⟩, ⟨28, true, (316949/1000000)⟩, ⟨139, true, (6489/50000)⟩, ⟨58, true, (259203/1000000)⟩, ⟨17, false, (558643/1000000)⟩, ⟨368, false, (367845795611/687500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (234299/500000)⟩, ⟨128, false, (920925028931/1100000000000)⟩, ⟨246, false, (330497377953/500000000000)⟩, ⟨59, false, (129359975277/200000000000)⟩, ⟨15, false, (12936401263/20000000000)⟩, ⟨39, false, (8175794747/10000000000)⟩, ⟨38, false, (1230602065337/2200000000000)⟩, ⟨13, false, (12936401263/20000000000)⟩, ⟨34, false, (20214091159/25000000000)⟩, ⟨28, false, (5766627699439/11000000000000)⟩, ⟨24, false, (86060074673/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (553086092547/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (265701/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (27199/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (487305253803/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (4785908841/25000000000)⟩, ⟨35, true, (265701/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 21, 25, 31, 55, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [27, 13, 64, 65, 58, 8, 12], ⟨678, true, (3193/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [27, 10, 60, 66, 69, 8], ⟨36, true, (128727/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [22, 38, 63, 66, 8, 40, 2], ⟨569, true, (71113/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [23, 39, 64, 67, 19, 37, 14], ⟨689, true, (137431/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [29, 8, 55, 57, 59, 51, 19], ⟨378, true, (62373/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [26, 4, 0, 48, 75, 74, 22], ⟨27, true, (5277/40000)⟩⟩, ⟨.polynomial 27, [12, 34], ⟨359, true, (35853/250000)⟩⟩, ⟨.polynomial 28, [1, 65, 57], ⟨28, true, (12717/40000)⟩⟩]
def state15 : List Endpoint := [⟨28, true, (12717/40000)⟩, ⟨359, true, (35853/250000)⟩, ⟨27, true, (5277/40000)⟩, ⟨378, true, (62373/500000)⟩, ⟨689, true, (137431/1000000)⟩, ⟨569, true, (71113/500000)⟩, ⟨36, true, (128727/1000000)⟩, ⟨678, true, (3193/31250)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [6, 72, 53], ⟨13, true, (314727/1000000)⟩⟩, ⟨.polynomial 30, [19, 67, 4], ⟨38, true, (318879/1000000)⟩⟩, ⟨.polynomial 31, [8, 69, 24], ⟨39, true, (363949/1000000)⟩⟩, ⟨.polynomial 32, [77, 70, 12], ⟨49, true, (168829/500000)⟩⟩, ⟨.polynomial 33, [77, 71, 9], ⟨59, true, (164113/500000)⟩⟩, ⟨.polynomial 34, [73, 72, 9], ⟨89, true, (323431/1000000)⟩⟩, ⟨.polynomial 35, [67, 65, 18], ⟨246, true, (8031/25000)⟩⟩, ⟨.polynomial 36, [68, 64, 18], ⟨249, true, (74243/200000)⟩⟩]
def state16 : List Endpoint := [⟨249, true, (74243/200000)⟩, ⟨246, true, (8031/25000)⟩, ⟨89, true, (323431/1000000)⟩, ⟨59, true, (164113/500000)⟩, ⟨49, true, (168829/500000)⟩, ⟨39, true, (363949/1000000)⟩, ⟨38, true, (318879/1000000)⟩, ⟨13, true, (314727/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 37, [60, 11, 28], ⟨138, true, (45183/125000)⟩⟩, ⟨.polynomial 38, [60, 12, 16], ⟨368, true, (159961/500000)⟩⟩, ⟨.polynomial 1, [86, 77, 7, 83, 44], ⟨36, true, (128737/1000000)⟩⟩, ⟨.polynomial 2, [87, 66, 9, 67, 50], ⟨358, true, (57377/500000)⟩⟩, ⟨.polynomial 3, [66, 2, 0, 65, 42], ⟨356, true, (130927/500000)⟩⟩, ⟨.polynomial 7, [11, 63, 40, 68, 44], ⟨48, true, (14341/125000)⟩⟩, ⟨.polynomial 39, [69, 61, 5, 64, 45], ⟨148, true, (3801/31250)⟩⟩, ⟨.polynomial 8, [68, 10, 58, 91, 41, 88, 50], ⟨369, true, (142257/1000000)⟩⟩]
def state17 : List Endpoint := [⟨369, true, (142257/1000000)⟩, ⟨148, true, (3801/31250)⟩, ⟨48, true, (14341/125000)⟩, ⟨356, true, (130927/500000)⟩, ⟨358, true, (57377/500000)⟩, ⟨36, true, (128737/1000000)⟩, ⟨368, true, (159961/500000)⟩, ⟨138, true, (45183/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 11, [70, 83, 69, 11, 3, 86, 52], ⟨156, true, (127569/1000000)⟩⟩, ⟨.polynomial 12, [70, 11, 7, 87, 8, 84, 53], ⟨168, true, (57149/500000)⟩⟩, ⟨.polynomial 13, [89, 78, 84, 80, 31, 79, 59], ⟨178, true, (143987/1000000)⟩⟩, ⟨.polynomial 14, [85, 11, 13, 80, 84, 79, 60], ⟨789, true, (411/3125)⟩⟩, ⟨.polynomial 40, [19, 78, 72, 20, 91, 83, 52], ⟨37, true, (101269/1000000)⟩⟩, ⟨.polynomial 16, [94, 47, 88, 75, 16, 74, 59], ⟨569, true, (142257/1000000)⟩⟩, ⟨.polynomial 18, [78, 88, 97, 25, 98, 71, 61], ⟨578, true, (53149/500000)⟩⟩, ⟨.polynomial 19, [12, 90, 7], ⟨39, true, (181997/500000)⟩⟩]
def state18 : List Endpoint := [⟨39, true, (181997/500000)⟩, ⟨578, true, (53149/500000)⟩, ⟨569, true, (142257/1000000)⟩, ⟨37, true, (101269/1000000)⟩, ⟨789, true, (411/3125)⟩, ⟨178, true, (143987/1000000)⟩, ⟨168, true, (57149/500000)⟩, ⟨156, true, (127569/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [97, 91, 2], ⟨59, true, (328257/1000000)⟩⟩, ⟨.polynomial 24, [97, 93, 7], ⟨18, true, (150149/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [66, 84, 92, 28, 100, 19, 36], ⟨467, true, (67833/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [67, 85, 93, 29, 23, 19, 75], ⟨479, true, (185757/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [66, 81, 100, 17, 14, 83, 13], ⟨468, true, (50911/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [66, 32, 95, 8, 4, 30, 74], ⟨579, true, (153847/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [65, 13, 102, 103, 96, 7, 11], ⟨678, true, (51121/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [65, 9, 98, 104, 107, 7], ⟨36, true, (16093/125000)⟩⟩]
def state19 : List Endpoint := [⟨36, true, (16093/125000)⟩, ⟨678, true, (51121/500000)⟩, ⟨579, true, (153847/1000000)⟩, ⟨468, true, (50911/500000)⟩, ⟨479, true, (185757/1000000)⟩, ⟨467, true, (67833/500000)⟩, ⟨18, true, (150149/500000)⟩, ⟨59, true, (328257/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨36, true, (16093/125000)⟩, ⟨678, true, (51121/500000)⟩, ⟨579, true, (153847/1000000)⟩, ⟨468, true, (50911/500000)⟩, ⟨479, true, (185757/1000000)⟩, ⟨467, true, (67833/500000)⟩, ⟨18, true, (150149/500000)⟩, ⟨59, true, (328257/1000000)⟩, ⟨37, true, (101269/1000000)⟩, ⟨789, true, (411/3125)⟩, ⟨178, true, (143987/1000000)⟩, ⟨369, true, (142257/1000000)⟩, ⟨368, true, (159961/500000)⟩, ⟨89, true, (323431/1000000)⟩, ⟨28, true, (12717/40000)⟩, ⟨139, true, (6489/50000)⟩, ⟨58, true, (259203/1000000)⟩, ⟨17, false, (558643/1000000)⟩, ⟨368, false, (367845795611/687500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (234299/500000)⟩, ⟨128, false, (920925028931/1100000000000)⟩, ⟨246, false, (330497377953/500000000000)⟩, ⟨59, false, (129359975277/200000000000)⟩, ⟨15, false, (12936401263/20000000000)⟩, ⟨39, false, (8175794747/10000000000)⟩, ⟨38, false, (1230602065337/2200000000000)⟩, ⟨13, false, (12936401263/20000000000)⟩, ⟨34, false, (20214091159/25000000000)⟩, ⟨28, false, (5766627699439/11000000000000)⟩, ⟨24, false, (86060074673/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (553086092547/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (265701/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (27199/200000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (487305253803/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (4785908841/25000000000)⟩, ⟨35, true, (265701/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 16, 22, 26, 32, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [17, 33, 57, 60, 7, 35, 2], ⟨569, true, (142293/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [18, 34, 58, 61, 14, 32, 10], ⟨689, true, (137773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [24, 7, 49, 51, 53, 45, 14], ⟨378, true, (124927/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [21, 4, 0, 42, 69, 68, 17], ⟨27, true, (26419/200000)⟩⟩, ⟨.polynomial 27, [11, 29], ⟨359, true, (35857/250000)⟩⟩, ⟨.polynomial 28, [1, 59, 51], ⟨28, true, (63619/200000)⟩⟩, ⟨.polynomial 29, [6, 66, 47], ⟨13, true, (39343/125000)⟩⟩, ⟨.polynomial 30, [15, 61, 4], ⟨38, true, (79799/250000)⟩⟩]
def state20 : List Endpoint := [⟨38, true, (79799/250000)⟩, ⟨13, true, (39343/125000)⟩, ⟨28, true, (63619/200000)⟩, ⟨359, true, (35857/250000)⟩, ⟨27, true, (26419/200000)⟩, ⟨378, true, (124927/1000000)⟩, ⟨689, true, (137773/1000000)⟩, ⟨569, true, (142293/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [8, 63, 19], ⟨39, true, (364001/1000000)⟩⟩, ⟨.polynomial 33, [70, 64, 8], ⟨59, true, (328293/1000000)⟩⟩, ⟨.polynomial 34, [66, 65, 8], ⟨89, true, (323773/1000000)⟩⟩, ⟨.polynomial 35, [60, 58, 16], ⟨246, true, (160833/500000)⟩⟩, ⟨.polynomial 36, [61, 57, 16], ⟨249, true, (371757/1000000)⟩⟩, ⟨.polynomial 37, [53, 10, 23], ⟨138, true, (180957/500000)⟩⟩, ⟨.polynomial 38, [53, 11, 15], ⟨368, true, (320169/1000000)⟩⟩, ⟨.polynomial 1, [79, 70, 6, 76, 38], ⟨36, true, (25749/200000)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (25749/200000)⟩, ⟨368, true, (320169/1000000)⟩, ⟨138, true, (180957/500000)⟩, ⟨249, true, (371757/1000000)⟩, ⟨246, true, (160833/500000)⟩, ⟨89, true, (323773/1000000)⟩, ⟨59, true, (328293/1000000)⟩, ⟨39, true, (364001/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 2, [80, 59, 8, 60, 44], ⟨358, true, (114807/1000000)⟩⟩, ⟨.polynomial 3, [59, 2, 0, 58, 36], ⟨356, true, (262051/1000000)⟩⟩, ⟨.polynomial 7, [10, 56, 34, 61, 38], ⟨48, true, (114791/1000000)⟩⟩, ⟨.polynomial 39, [62, 55, 5, 57, 39], ⟨148, true, (121721/1000000)⟩⟩, ⟨.polynomial 8, [61, 10, 52, 84, 35, 81, 44], ⟨369, true, (142267/1000000)⟩⟩, ⟨.polynomial 11, [63, 76, 62, 11, 3, 79, 46], ⟨156, true, (127599/1000000)⟩⟩, ⟨.polynomial 12, [63, 11, 7, 80, 8, 77, 47], ⟨168, true, (7151/62500)⟩⟩, ⟨.polynomial 13, [82, 71, 77, 73, 29, 72, 53], ⟨178, true, (36019/250000)⟩⟩]
def state22 : List Endpoint := [⟨178, true, (36019/250000)⟩, ⟨168, true, (7151/62500)⟩, ⟨156, true, (127599/1000000)⟩, ⟨369, true, (142267/1000000)⟩, ⟨148, true, (121721/1000000)⟩, ⟨48, true, (114791/1000000)⟩, ⟨356, true, (262051/1000000)⟩, ⟨358, true, (114807/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 14, [78, 11, 13, 73, 77, 72, 54], ⟨789, true, (131639/1000000)⟩⟩, ⟨.polynomial 40, [18, 71, 65, 19, 84, 76, 46], ⟨37, true, (10129/100000)⟩⟩, ⟨.polynomial 18, [70, 80, 89, 23, 90, 63, 54], ⟨578, true, (106341/1000000)⟩⟩, ⟨.polynomial 19, [11, 82, 6], ⟨39, true, (91003/250000)⟩⟩, ⟨.polynomial 24, [88, 84, 5], ⟨18, true, (4694/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [58, 75, 83, 25, 91, 17, 32], ⟨467, true, (33947/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [57, 71, 90, 14, 11, 73, 10], ⟨468, true, (101849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [57, 28, 85, 5, 21, 26, 65], ⟨579, true, (153933/1000000)⟩⟩]
def state23 : List Endpoint := [⟨579, true, (153933/1000000)⟩, ⟨468, true, (101849/1000000)⟩, ⟨467, true, (33947/250000)⟩, ⟨18, true, (4694/15625)⟩, ⟨39, true, (91003/250000)⟩, ⟨578, true, (106341/1000000)⟩, ⟨37, true, (10129/100000)⟩, ⟨789, true, (131639/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨579, true, (153933/1000000)⟩, ⟨468, true, (101849/1000000)⟩, ⟨467, true, (33947/250000)⟩, ⟨18, true, (4694/15625)⟩, ⟨39, true, (91003/250000)⟩, ⟨578, true, (106341/1000000)⟩, ⟨37, true, (10129/100000)⟩, ⟨789, true, (131639/1000000)⟩, ⟨178, true, (36019/250000)⟩, ⟨156, true, (127599/1000000)⟩, ⟨369, true, (142267/1000000)⟩, ⟨368, true, (320169/1000000)⟩, ⟨89, true, (323773/1000000)⟩, ⟨59, true, (328293/1000000)⟩, ⟨28, true, (63619/200000)⟩, ⟨569, true, (142293/1000000)⟩, ⟨58, true, (259203/1000000)⟩, ⟨17, false, (558643/1000000)⟩, ⟨368, false, (367845795611/687500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (234299/500000)⟩, ⟨128, false, (920925028931/1100000000000)⟩, ⟨246, false, (330497377953/500000000000)⟩, ⟨59, false, (129359975277/200000000000)⟩, ⟨15, false, (12936401263/20000000000)⟩, ⟨39, false, (8175794747/10000000000)⟩, ⟨38, false, (1230602065337/2200000000000)⟩, ⟨13, false, (12936401263/20000000000)⟩, ⟨34, false, (20214091159/25000000000)⟩, ⟨28, false, (5766627699439/11000000000000)⟩, ⟨24, false, (86060074673/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (553086092547/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (265701/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (27199/200000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (487305253803/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (4785908841/25000000000)⟩, ⟨35, true, (265701/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 17, 21, 22, 26, 31, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [24, 9, 57, 58, 51, 5, 8], ⟨678, true, (102261/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [24, 16, 53, 59, 62, 5], ⟨36, true, (64373/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [19, 34, 56, 59, 15, 36, 2], ⟨569, true, (71157/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [20, 35, 57, 60, 15, 34, 10], ⟨689, true, (2757/20000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [26, 6, 49, 51, 53, 46, 15], ⟨378, true, (62481/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [23, 4, 0, 43, 68, 67, 19], ⟨27, true, (1057/8000)⟩⟩, ⟨.polynomial 27, [19, 31], ⟨359, true, (143443/1000000)⟩⟩, ⟨.polynomial 28, [1, 58, 51], ⟨28, true, (509/1600)⟩⟩]
def state24 : List Endpoint := [⟨28, true, (509/1600)⟩, ⟨359, true, (143443/1000000)⟩, ⟨27, true, (1057/8000)⟩, ⟨378, true, (62481/500000)⟩, ⟨689, true, (2757/20000)⟩, ⟨569, true, (71157/500000)⟩, ⟨36, true, (64373/500000)⟩, ⟨678, true, (102261/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 29, [6, 65, 48], ⟨13, true, (157373/500000)⟩⟩, ⟨.polynomial 30, [15, 60, 4], ⟨38, true, (79813/250000)⟩⟩, ⟨.polynomial 31, [8, 62, 20], ⟨39, true, (364013/1000000)⟩⟩, ⟨.polynomial 33, [69, 63, 8], ⟨59, true, (164157/500000)⟩⟩, ⟨.polynomial 34, [65, 64, 8], ⟨89, true, (6477/20000)⟩⟩, ⟨.polynomial 35, [60, 58, 15], ⟨246, true, (80447/250000)⟩⟩, ⟨.polynomial 37, [53, 9, 22], ⟨138, true, (181019/500000)⟩⟩, ⟨.polynomial 38, [53, 10, 14], ⟨368, true, (320223/1000000)⟩⟩]
def state25 : List Endpoint := [⟨368, true, (320223/1000000)⟩, ⟨138, true, (181019/500000)⟩, ⟨246, true, (80447/250000)⟩, ⟨89, true, (6477/20000)⟩, ⟨59, true, (164157/500000)⟩, ⟨39, true, (364013/1000000)⟩, ⟨38, true, (79813/250000)⟩, ⟨13, true, (157373/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 1, [77, 68, 5, 74, 39], ⟨36, true, (128747/1000000)⟩⟩, ⟨.polynomial 2, [78, 59, 7, 60, 45], ⟨358, true, (114817/1000000)⟩⟩, ⟨.polynomial 3, [59, 2, 0, 58, 37], ⟨356, true, (131047/500000)⟩⟩, ⟨.polynomial 7, [9, 56, 35, 61, 39], ⟨48, true, (57401/500000)⟩⟩, ⟨.polynomial 39, [62, 55, 5, 57, 40], ⟨148, true, (60873/500000)⟩⟩, ⟨.polynomial 11, [62, 73, 61, 9, 2, 76, 46], ⟨156, true, (63803/500000)⟩⟩, ⟨.polynomial 12, [62, 9, 6, 77, 7, 74, 47], ⟨168, true, (22889/200000)⟩⟩, ⟨.polynomial 13, [79, 69, 74, 71, 26, 70, 53], ⟨178, true, (36023/250000)⟩⟩]
def state26 : List Endpoint := [⟨178, true, (36023/250000)⟩, ⟨168, true, (22889/200000)⟩, ⟨156, true, (63803/500000)⟩, ⟨148, true, (60873/500000)⟩, ⟨48, true, (57401/500000)⟩, ⟨356, true, (131047/500000)⟩, ⟨358, true, (114817/1000000)⟩, ⟨36, true, (128747/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [15, 68, 63, 16, 80, 73, 45], ⟨37, true, (50647/500000)⟩⟩, ⟨.polynomial 18, [68, 76, 85, 20, 86, 61, 53], ⟨578, true, (106349/1000000)⟩⟩, ⟨.polynomial 43, [9, 83, 66], ⟨13, true, (314747/1000000)⟩⟩, ⟨.polynomial 24, [84, 80, 4], ⟨18, true, (60089/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [57, 72, 79, 22, 87, 14, 29], ⟨467, true, (135817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [56, 69, 86, 12, 9, 71, 8], ⟨468, true, (3183/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [56, 25, 81, 5, 18, 23, 63], ⟨579, true, (30791/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [55, 9, 88, 89, 82, 5, 7], ⟨678, true, (20453/200000)⟩⟩]
def state27 : List Endpoint := [⟨678, true, (20453/200000)⟩, ⟨579, true, (30791/200000)⟩, ⟨468, true, (3183/31250)⟩, ⟨467, true, (135817/1000000)⟩, ⟨18, true, (60089/200000)⟩, ⟨13, true, (314747/1000000)⟩, ⟨578, true, (106349/1000000)⟩, ⟨37, true, (50647/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨678, true, (20453/200000)⟩, ⟨579, true, (30791/200000)⟩, ⟨468, true, (3183/31250)⟩, ⟨467, true, (135817/1000000)⟩, ⟨18, true, (60089/200000)⟩, ⟨13, true, (314747/1000000)⟩, ⟨37, true, (50647/500000)⟩, ⟨368, true, (320223/1000000)⟩, ⟨59, true, (164157/500000)⟩, ⟨28, true, (509/1600)⟩, ⟨17, false, (558643/1000000)⟩, ⟨368, false, (367845795611/687500000000)⟩, ⟨138, false, (69/100)⟩, ⟨128, false, (920925028931/1100000000000)⟩, ⟨246, false, (330497377953/500000000000)⟩, ⟨15, false, (12936401263/20000000000)⟩, ⟨39, false, (8175794747/10000000000)⟩, ⟨38, false, (1230602065337/2200000000000)⟩, ⟨34, false, (20214091159/25000000000)⟩, ⟨28, false, (5766627699439/11000000000000)⟩, ⟨24, false, (86060074673/125000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (265701/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (27199/200000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (487305253803/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (4785908841/25000000000)⟩, ⟨35, true, (265701/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 16, 20, 24, 49, 50, 51, 53, 54, 56, 57, 58, 60, 61, 62, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [10, 21, 40, 43, 8, 23, 1], ⟨569, true, (142321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [15, 4, 33, 35, 37, 30, 8], ⟨378, true, (124969/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [13, 2, 0, 27, 51, 50, 11], ⟨27, true, (13213/100000)⟩⟩, ⟨.polynomial 27, [11, 19], ⟨359, true, (143453/1000000)⟩⟩, ⟨.polynomial 28, [1, 42, 35], ⟨28, true, (31813/100000)⟩⟩, ⟨.polynomial 30, [11, 43, 3], ⟨38, true, (319263/1000000)⟩⟩, ⟨.polynomial 33, [50, 45, 5], ⟨59, true, (328321/1000000)⟩⟩, ⟨.polynomial 35, [41, 39, 10], ⟨246, true, (321817/1000000)⟩⟩]
def state28 : List Endpoint := [⟨246, true, (321817/1000000)⟩, ⟨59, true, (328321/1000000)⟩, ⟨38, true, (319263/1000000)⟩, ⟨28, true, (31813/100000)⟩, ⟨359, true, (143453/1000000)⟩, ⟨27, true, (13213/100000)⟩, ⟨378, true, (124969/1000000)⟩, ⟨569, true, (142321/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 38, [33, 6, 8], ⟨368, true, (160117/500000)⟩⟩, ⟨.polynomial 2, [56, 38, 3, 39, 27], ⟨358, true, (114819/1000000)⟩⟩, ⟨.polynomial 3, [38, 1, 0, 37, 22], ⟨356, true, (262103/1000000)⟩⟩, ⟨.polynomial 11, [39, 50, 38, 4, 0, 52, 27], ⟨156, true, (15951/125000)⟩⟩, ⟨.polynomial 13, [54, 45, 50, 47, 16, 46, 32], ⟨178, true, (4503/31250)⟩⟩, ⟨.polynomial 18, [43, 51, 59, 11, 60, 37, 31], ⟨578, true, (2127/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [33, 45, 52, 11, 59, 6, 16], ⟨467, true, (8489/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [32, 13, 53, 21, 8, 11, 37], ⟨579, true, (153961/1000000)⟩⟩]
def state29 : List Endpoint := [⟨579, true, (153961/1000000)⟩, ⟨467, true, (8489/62500)⟩, ⟨578, true, (2127/20000)⟩, ⟨178, true, (4503/31250)⟩, ⟨156, true, (15951/125000)⟩, ⟨356, true, (262103/1000000)⟩, ⟨358, true, (114819/1000000)⟩, ⟨368, true, (160117/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [31, 4, 59, 60, 54, 2, 3], ⟨678, true, (51133/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [27, 38, 57, 60, 10, 40, 1], ⟨569, true, (142323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [32, 3, 50, 52, 54, 47, 9], ⟨378, true, (124971/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [30, 2, 0, 44, 68, 67, 14], ⟨27, true, (132131/1000000)⟩⟩, ⟨.polynomial 27, [13, 36], ⟨359, true, (4483/31250)⟩⟩, ⟨.polynomial 28, [1, 59, 52], ⟨28, true, (318131/1000000)⟩⟩, ⟨.polynomial 33, [66, 61, 4], ⟨59, true, (328323/1000000)⟩⟩, ⟨.polynomial 40, [28, 54, 49, 1, 65, 59, 36], ⟨37, true, (20259/200000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (20259/200000)⟩, ⟨59, true, (328323/1000000)⟩, ⟨28, true, (318131/1000000)⟩, ⟨359, true, (4483/31250)⟩, ⟨27, true, (132131/1000000)⟩, ⟨378, true, (124971/1000000)⟩, ⟨569, true, (142323/1000000)⟩, ⟨678, true, (51133/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨37, true, (20259/200000)⟩, ⟨59, true, (328323/1000000)⟩, ⟨359, true, (4483/31250)⟩, ⟨378, true, (124971/1000000)⟩, ⟨678, true, (51133/500000)⟩, ⟨17, false, (558643/1000000)⟩, ⟨38, false, (1230602065337/2200000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 3, 5, 7, 34, 41, 45, 46, 47, 48, 51, 53, 61, 62, 63, 64, 66, 67, 68, 73] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [0, 14, 3], ⟨38, true, (159633/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [7, 4, 15, 1, 2, 3, 9], ⟨579, true, (153963/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [7, 9, 18, 20, 3, 11, 0], ⟨569, true, (35581/250000)⟩⟩, ⟨.polynomial 33, [22, 18, 0], ⟨59, true, (82081/250000)⟩⟩]
def state31 : List Endpoint := [⟨59, true, (82081/250000)⟩, ⟨569, true, (35581/250000)⟩, ⟨579, true, (153963/1000000)⟩, ⟨38, true, (159633/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-159633/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-82081/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-279/1000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-51133/500000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (159633/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((159633/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (82081/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((82081/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (51133/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((51133/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((25353/200000),(450277/1000000)), ((62293/500000),(283261/500000)), ((106453/200000),(34327/40000)), ((424941/1000000),(34327/40000)), ((106453/200000),(34327/40000)), ((573743/1000000),(174647/200000)), ((124541/1000000),(396693/1000000)), ((180767/500000),(319127/500000)), ((2989/8000),(34327/40000)), ((25353/200000),(503609/1000000)), ((11736/15625),1), ((101607/500000),(31657/55000)), ((62293/500000),(483023/1000000)), ((92907/125000),1)]

def box0 : Box := [((125713/1000000),(456333/1000000)), ((62113/500000),(569447/1000000)), ((265701/500000),(430139/500000)), ((424767/1000000),(172801/200000)), ((265701/500000),(172801/200000)), ((285009/500000),(874287/1000000)), ((31059/250000),(405119/1000000)), ((357809/1000000),(160373/250000)), ((372243/1000000),(172801/200000)), ((25137/200000),(509487/1000000)), ((373321/500000),1), ((99199/500000),(31657/55000)), ((62113/500000),(61059/125000)), ((369739/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(125713/1000000)⟩, ⟨1,11,true,(99199/500000)⟩, ⟨2,12,false,(61059/125000)⟩, ⟨3,2,false,(430139/500000)⟩, ⟨3,10,true,(373321/500000)⟩, ⟨4,5,false,(874287/1000000)⟩, ⟨4,13,true,(369739/500000)⟩, ⟨5,6,true,(31059/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125713/1000000),(453739/1000000)), ((62113/500000),(569447/1000000)), ((265701/500000),(430139/500000)), ((424767/1000000),(172801/200000)), ((265701/500000),(172801/200000)), ((285009/500000),(874287/1000000)), ((31059/250000),(6278/15625)), ((357809/1000000),(159981/250000)), ((93177/250000),(430139/500000)), ((126349/1000000),(7889/15625)), ((373321/500000),1), ((99199/500000),(31657/55000)), ((62113/500000),(61059/125000)), ((369739/500000),1)]
def cutGroup1 : List Cut := [⟨6,6,false,(40183/100000)⟩, ⟨6,7,false,(159981/250000)⟩, ⟨7,9,true,(126349/1000000)⟩, ⟨8,8,false,(430139/500000)⟩, ⟨9,8,true,(93177/250000)⟩, ⟨10,9,false,(7889/15625)⟩, ⟨11,0,false,(453739/1000000)⟩, ⟨11,6,false,(6278/15625)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((126349/1000000),(453739/1000000)), ((124447/1000000),(569447/1000000)), ((265701/500000),(430139/500000)), ((424767/1000000),(430139/500000)), ((265701/500000),(430139/500000)), ((285637/500000),(873651/1000000)), ((31059/250000),(6278/15625)), ((71813/200000),(159981/250000)), ((93177/250000),(430139/500000)), ((126349/1000000),(7889/15625)), ((373321/500000),1), ((99199/500000),(31657/55000)), ((124447/1000000),(61059/125000)), ((369739/500000),1)]
def cutGroup2 : List Cut := [⟨11,7,true,(71813/200000)⟩, ⟨12,4,false,(430139/500000)⟩, ⟨13,0,true,(126349/1000000)⟩, ⟨14,5,false,(873651/1000000)⟩, ⟨15,12,true,(124447/1000000)⟩, ⟨16,1,true,(124447/1000000)⟩, ⟨17,5,true,(285637/500000)⟩, ⟨18,3,false,(430139/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((126387/1000000),(453739/1000000)), ((124447/1000000),(283791/500000)), ((132983/250000),(858951/1000000)), ((212437/500000),(430139/500000)), ((132983/250000),(430139/500000)), ((285637/500000),(873651/1000000)), ((31059/250000),(6278/15625)), ((71813/200000),(159981/250000)), ((93177/250000),(430139/500000)), ((126349/1000000),(7889/15625)), ((373321/500000),1), ((200937/1000000),(31657/55000)), ((124447/1000000),(96891/200000)), ((369739/500000),1)]
def cutGroup3 : List Cut := [⟨19,1,false,(283791/500000)⟩, ⟨19,3,true,(212437/500000)⟩, ⟨20,2,true,(132983/250000)⟩, ⟨21,4,true,(132983/250000)⟩, ⟨0,0,true,(126387/1000000)⟩, ⟨1,11,true,(200937/1000000)⟩, ⟨2,12,false,(96891/200000)⟩, ⟨3,2,false,(858951/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((126387/1000000),(453739/1000000)), ((124447/1000000),(283791/500000)), ((132983/250000),(858951/1000000)), ((212437/500000),(430139/500000)), ((132983/250000),(430139/500000)), ((285637/500000),(873613/1000000)), ((6223/50000),(199729/500000)), ((71813/200000),(638757/1000000)), ((93177/250000),(858951/1000000)), ((15827/125000),(7889/15625)), ((187341/250000),1), ((200937/1000000),(31657/55000)), ((124447/1000000),(96891/200000)), ((741397/1000000),1)]
def cutGroup4 : List Cut := [⟨3,10,true,(187341/250000)⟩, ⟨4,5,false,(873613/1000000)⟩, ⟨4,13,true,(741397/1000000)⟩, ⟨5,6,true,(6223/50000)⟩, ⟨6,6,false,(199729/500000)⟩, ⟨6,7,false,(638757/1000000)⟩, ⟨7,9,true,(15827/125000)⟩, ⟨8,8,false,(858951/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((15827/125000),(90253/200000)), ((124447/1000000),(283791/500000)), ((132983/250000),(858951/1000000)), ((212437/500000),(430139/500000)), ((132983/250000),(858951/1000000)), ((285637/500000),(109173/125000)), ((6223/50000),(79619/200000)), ((4511/12500),(638757/1000000)), ((373381/1000000),(858951/1000000)), ((15827/125000),(503993/1000000)), ((187341/250000),1), ((200937/1000000),(31657/55000)), ((124447/1000000),(96891/200000)), ((741397/1000000),1)]
def cutGroup5 : List Cut := [⟨9,8,true,(373381/1000000)⟩, ⟨10,9,false,(503993/1000000)⟩, ⟨11,0,false,(90253/200000)⟩, ⟨11,6,false,(79619/200000)⟩, ⟨11,7,true,(4511/12500)⟩, ⟨12,4,false,(858951/1000000)⟩, ⟨13,0,true,(15827/125000)⟩, ⟨14,5,false,(109173/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((15827/125000),(90253/200000)), ((15567/125000),(283457/500000)), ((266073/500000),(858951/1000000)), ((424917/1000000),(858951/1000000)), ((266073/500000),(858951/1000000)), ((573089/1000000),(109173/125000)), ((6223/50000),(79619/200000)), ((4511/12500),(638757/1000000)), ((373381/1000000),(858951/1000000)), ((15827/125000),(503993/1000000)), ((187341/250000),1), ((200937/1000000),(31657/55000)), ((15567/125000),(96891/200000)), ((741397/1000000),1)]
def cutGroup6 : List Cut := [⟨15,12,true,(15567/125000)⟩, ⟨16,1,true,(15567/125000)⟩, ⟨17,5,true,(573089/1000000)⟩, ⟨18,3,false,(858951/1000000)⟩, ⟨19,1,false,(283457/500000)⟩, ⟨19,3,true,(424917/1000000)⟩, ⟨20,2,true,(266073/500000)⟩, ⟨21,4,true,(266073/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126631/1000000),(90253/200000)), ((15567/125000),(283457/500000)), ((266073/500000),(34327/40000)), ((424917/1000000),(858951/1000000)), ((266073/500000),(858951/1000000)), ((573089/1000000),(873369/1000000)), ((124541/1000000),(79619/200000)), ((4511/12500),(638757/1000000)), ((373381/1000000),(858951/1000000)), ((15827/125000),(503993/1000000)), ((11736/15625),1), ((101607/500000),(31657/55000)), ((15567/125000),(483023/1000000)), ((92907/125000),1)]
def cutGroup7 : List Cut := [⟨0,0,true,(126631/1000000)⟩, ⟨1,11,true,(101607/500000)⟩, ⟨2,12,false,(483023/1000000)⟩, ⟨3,2,false,(34327/40000)⟩, ⟨3,10,true,(11736/15625)⟩, ⟨4,5,false,(873369/1000000)⟩, ⟨4,13,true,(92907/125000)⟩, ⟨5,6,true,(124541/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126631/1000000),(450277/1000000)), ((15567/125000),(283457/500000)), ((266073/500000),(34327/40000)), ((424917/1000000),(858951/1000000)), ((266073/500000),(858951/1000000)), ((573089/1000000),(873369/1000000)), ((124541/1000000),(396693/1000000)), ((4511/12500),(319127/500000)), ((2989/8000),(34327/40000)), ((25353/200000),(503609/1000000)), ((11736/15625),1), ((101607/500000),(31657/55000)), ((15567/125000),(483023/1000000)), ((92907/125000),1)]
def cutGroup8 : List Cut := [⟨6,6,false,(39709/100000)⟩, ⟨6,7,false,(319127/500000)⟩, ⟨7,9,true,(25353/200000)⟩, ⟨8,8,false,(34327/40000)⟩, ⟨9,8,true,(2989/8000)⟩, ⟨10,9,false,(503609/1000000)⟩, ⟨11,0,false,(450277/1000000)⟩, ⟨11,6,false,(396693/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((25353/200000),(450277/1000000)), ((62293/500000),(283457/500000)), ((266073/500000),(34327/40000)), ((424917/1000000),(34327/40000)), ((266073/500000),(34327/40000)), ((573743/1000000),(174647/200000)), ((124541/1000000),(396693/1000000)), ((180767/500000),(319127/500000)), ((2989/8000),(34327/40000)), ((25353/200000),(503609/1000000)), ((11736/15625),1), ((101607/500000),(31657/55000)), ((62293/500000),(483023/1000000)), ((92907/125000),1)]
def cutGroup9 : List Cut := [⟨11,7,true,(180767/500000)⟩, ⟨12,4,false,(34327/40000)⟩, ⟨13,0,true,(25353/200000)⟩, ⟨14,5,false,(174647/200000)⟩, ⟨15,12,true,(62293/500000)⟩, ⟨16,1,true,(62293/500000)⟩, ⟨17,5,true,(573743/1000000)⟩, ⟨18,3,false,(34327/40000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨19,1,false,(283261/500000)⟩, ⟨19,3,true,(424941/1000000)⟩, ⟨20,2,true,(106453/200000)⟩, ⟨21,4,true,(106453/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  exact coordinate_bounds p hbox hs hstate31


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hAFP hAEQ hAPS hAQR hBEQ
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hAQR hBEQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.BoundsRpmppp
