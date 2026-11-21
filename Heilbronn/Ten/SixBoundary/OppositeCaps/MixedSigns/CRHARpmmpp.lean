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

/-! The scalar contradiction of the HA/CR route rpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmmpp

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (7,9,0) true, Bracket.fact (7,5,8) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (1,7,4) true, Bracket.fact (3,6,9) false, Bracket.fact (3,6,5) false, Bracket.fact (2,6,9) false, Bracket.fact (2,6,5) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) false, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) false :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,7,4) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (2,6,9) false) :: (Bracket.fact (2,6,5) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 3, .central false, .hull 2, false, false⟩, ⟨5, .hull 5, .central false, .hull 3, false, false⟩, ⟨6, .hull 4, .central false, .hull 2, false, false⟩, ⟨4, .central true, .hull 3, .hull 4, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,5,8) false) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central true, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (9,2,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,1,6,9⟩
def clause : Clause := [[(-1,[13, 69]), (1,[36, 19]), (-1,[39, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(1,[13, 146]), (-1,[14, 136]), (-1,[16, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(-1,[124, 69]), (-1,[149, 26]), (1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 6 2 1 8 9
def clause : Clause := [[(-1,[128, 69]), (-1,[189, 26]), (-1,[289, 16]), (1,[129, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(-1,[134, 78]), (-1,[148, 37]), (1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 4 0 1 7 8
def clause : Clause := [[(-1,[17, 248]), (1,[178, 24]), (-1,[78, 124]), (-1,[18, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.supportPent (0,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := earSupportTerms (3,0,1,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(1,[47, 138]), (-1,[478, 13]), (-1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.quad (0,2,3,1) [6] true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.quad (0,2,8,1) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (1,9,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,0,3,6,8⟩
def clause : Clause := [[(1,[13, 168]), (-1,[16, 138]), (-1,[18, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (0,7,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 4 0 1 8 9
def clause : Clause := [[(-1,[18, 249]), (-1,[189, 24]), (1,[89, 124]), (-1,[19, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 4 0 7 8 9
def clause : Clause := [[(-1,[78, 249]), (1,[789, 24]), (-1,[89, 247]), (-1,[79, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C15.terms (by
      have hO := p.occupied_ear 6 0 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C15.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 3 0 1 9 5 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,2,3,1) [6] true (by decide +kernel),
    quad_cost_clause p.domain hs (0,2,8,1) [6, 7] true (by decide +kernel),
    support_pent_clause p.domain hs (1,9,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [60, 48, 59, 52, 7], ⟨39, true, (21873/100000)⟩⟩, ⟨.polynomial 1, [60, 48, 0, 52, 7], ⟨36, true, (53401/500000)⟩⟩, ⟨.polynomial 2, [58, 32, 53, 36, 11], ⟨146, true, (99119/1000000)⟩⟩, ⟨.polynomial 3, [57, 33, 54, 34, 12], ⟨156, true, (99119/1000000)⟩⟩, ⟨.polynomial 4, [53, 23, 52, 24, 11], ⟨189, true, (11239/100000)⟩⟩, ⟨.polynomial 5, [47, 52, 29, 68, 44, 56, 7], ⟨46, true, (128681/1000000)⟩⟩, ⟨.polynomial 6, [44, 53, 1, 69, 41, 57, 8], ⟨68, true, (54159/500000)⟩⟩, ⟨.polynomial 7, [41, 53, 32, 65, 39, 57, 7], ⟨47, true, (107343/1000000)⟩⟩]
def state0 : List Endpoint := [⟨47, true, (107343/1000000)⟩, ⟨68, true, (54159/500000)⟩, ⟨46, true, (128681/1000000)⟩, ⟨189, true, (11239/100000)⟩, ⟨156, true, (99119/1000000)⟩, ⟨146, true, (99119/1000000)⟩, ⟨36, true, (53401/500000)⟩, ⟨39, true, (21873/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 48, 54, 50, 57, 49, 20], ⟨178, true, (33103/250000)⟩⟩, ⟨.polynomial 9, [7, 60, 39], ⟨13, true, (146401/500000)⟩⟩, ⟨.polynomial 10, [4, 61, 7], ⟨14, true, (401/1250)⟩⟩, ⟨.polynomial 11, [64, 62, 7], ⟨15, true, (285119/1000000)⟩⟩, ⟨.polynomial 12, [63, 5, 27], ⟨18, true, (147159/500000)⟩⟩, ⟨.polynomial 13, [63, 24], ⟨127, true, (80399/500000)⟩⟩, ⟨.polynomial 14, [3, 20], ⟨49, true, (184889/1000000)⟩⟩, ⟨.polynomial 15, [], ⟨12, false, (249/1000)⟩⟩]
def state1 : List Endpoint := [⟨12, false, (249/1000)⟩, ⟨49, true, (184889/1000000)⟩, ⟨127, true, (80399/500000)⟩, ⟨18, true, (147159/500000)⟩, ⟨15, true, (285119/1000000)⟩, ⟨14, true, (401/1250)⟩, ⟨13, true, (146401/500000)⟩, ⟨178, true, (33103/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [28, 57, 8, 78, 73, 59, 48], ⟨378, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [27, 54, 63, 79, 2, 56, 38], ⟨479, true, (1379/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, true⟩, [27, 48, 69, 16, 26, 18], ⟨368, false, (576649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [28, 49, 70, 17, 8, 53], ⟨146, true, (105009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [29, 50, 71, 18, 8, 51], ⟨156, true, (99981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [29, 4, 67, 79, 10, 55, 46], ⟨147, true, (193277/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,3, false⟩, [28, 36, 69, 73, 12, 21], ⟨36, true, (27441/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 7,8, false⟩, [29, 37, 70, 74, 69, 14, 36], ⟨678, true, (6341/62500)⟩⟩]
def state2 : List Endpoint := [⟨678, true, (6341/62500)⟩, ⟨36, true, (27441/250000)⟩, ⟨147, true, (193277/1000000)⟩, ⟨156, true, (99981/1000000)⟩, ⟨146, true, (105009/1000000)⟩, ⟨368, false, (576649/1000000)⟩, ⟨479, true, (1379/10000)⟩, ⟨378, true, (118069/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [28, 6, 60, 65, 87, 18, 71], ⟨67, true, (19357/200000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [6, 1, 8, 53, 90, 88, 86], ⟨27, true, (122997/1000000)⟩⟩, ⟨.polynomial 16, [86, 27], ⟨39, true, (251633/1000000)⟩⟩, ⟨.polynomial 17, [1, 73, 64], ⟨28, true, (308997/1000000)⟩⟩, ⟨.polynomial 18, [5, 79, 58], ⟨13, true, (73941/250000)⟩⟩, ⟨.polynomial 19, [23, 80, 9], ⟨14, true, (32669/100000)⟩⟩, ⟨.polynomial 20, [83, 81, 9], ⟨15, true, (285981/1000000)⟩⟩, ⟨.polynomial 21, [82, 6, 47], ⟨17, true, (56557/200000)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (56557/200000)⟩, ⟨15, true, (285981/1000000)⟩, ⟨14, true, (32669/100000)⟩, ⟨13, true, (73941/250000)⟩, ⟨28, true, (308997/1000000)⟩, ⟨39, true, (251633/1000000)⟩, ⟨27, true, (122997/1000000)⟩, ⟨67, true, (19357/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨17, true, (56557/200000)⟩, ⟨15, true, (285981/1000000)⟩, ⟨14, true, (32669/100000)⟩, ⟨13, true, (73941/250000)⟩, ⟨28, true, (308997/1000000)⟩, ⟨39, true, (251633/1000000)⟩, ⟨27, true, (122997/1000000)⟩, ⟨147, true, (193277/1000000)⟩, ⟨368, false, (576649/1000000)⟩, ⟨479, true, (1379/10000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨18, true, (147159/500000)⟩, ⟨178, true, (33103/250000)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 10, 13, 14, 15, 16, 18, 19, 23, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 75, 76, 77, 78, 79, 80, 83, 85, 87, 95, 96, 97] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 22, [51, 12, 7], ⟨124, true, (17883/40000)⟩⟩, ⟨.polynomial 23, [52, 49, 10], ⟨249, true, (3239/10000)⟩⟩, ⟨.polynomial 24, [14, 51, 16], ⟨128, true, (38621/100000)⟩⟩, ⟨.polynomial 1, [6, 59, 8, 61, 23], ⟨36, true, (5873/50000)⟩⟩, ⟨.polynomial 2, [6, 46, 62, 50, 27], ⟨146, true, (105839/1000000)⟩⟩, ⟨.polynomial 3, [6, 47, 63, 48, 28], ⟨156, true, (100103/1000000)⟩⟩, ⟨.polynomial 25, [8, 38, 63, 45, 27], ⟨149, true, (24561/250000)⟩⟩, ⟨.polynomial 4, [20, 39, 64, 40, 28], ⟨189, true, (28637/250000)⟩⟩]
def state4 : List Endpoint := [⟨189, true, (28637/250000)⟩, ⟨149, true, (24561/250000)⟩, ⟨156, true, (100103/1000000)⟩, ⟨146, true, (105839/1000000)⟩, ⟨36, true, (5873/50000)⟩, ⟨128, true, (38621/100000)⟩, ⟨249, true, (3239/10000)⟩, ⟨124, true, (17883/40000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 5, [7, 64, 1, 69, 6, 66, 24], ⟨46, true, (35111/250000)⟩⟩, ⟨.polynomial 6, [6, 65, 1, 70, 56, 67, 25], ⟨68, true, (125989/1000000)⟩⟩, ⟨.polynomial 8, [10, 60, 65, 9, 23, 61, 35], ⟨178, true, (138041/1000000)⟩⟩, ⟨.polynomial 26, [14, 60, 52, 15, 11, 63, 28], ⟨37, true, (49171/500000)⟩⟩, ⟨.polynomial 27, [47, 15, 67, 58, 72, 53, 27], ⟨47, true, (54801/500000)⟩⟩, ⟨.polynomial 9, [9, 71, 55], ⟨13, true, (15173/50000)⟩⟩, ⟨.polynomial 28, [2, 69, 24], ⟨38, true, (309411/1000000)⟩⟩, ⟨.polynomial 10, [6, 73, 10], ⟨14, true, (339283/1000000)⟩⟩]
def state5 : List Endpoint := [⟨14, true, (339283/1000000)⟩, ⟨38, true, (309411/1000000)⟩, ⟨13, true, (15173/50000)⟩, ⟨47, true, (54801/500000)⟩, ⟨37, true, (49171/500000)⟩, ⟨178, true, (138041/1000000)⟩, ⟨68, true, (125989/1000000)⟩, ⟨46, true, (35111/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 11, [75, 74, 10], ⟨15, true, (286103/1000000)⟩⟩, ⟨.polynomial 12, [75, 7, 45], ⟨18, true, (311989/1000000)⟩⟩, ⟨.polynomial 29, [59, 28, 7], ⟨138, true, (34911/100000)⟩⟩, ⟨.polynomial 30, [30], ⟨123, true, (1/5)⟩⟩, ⟨.polynomial 31, [31], ⟨128, true, (99/200)⟩⟩, ⟨.polynomial 13, [21, 32], ⟨127, true, (106977/500000)⟩⟩, ⟨.polynomial 32, [79, 33], ⟨129, true, (21109/100000)⟩⟩, ⟨.polynomial 14, [7, 43], ⟨49, true, (195541/1000000)⟩⟩]
def state6 : List Endpoint := [⟨49, true, (195541/1000000)⟩, ⟨129, true, (21109/100000)⟩, ⟨127, true, (106977/500000)⟩, ⟨128, true, (99/200)⟩, ⟨123, true, (1/5)⟩, ⟨138, true, (34911/100000)⟩, ⟨18, true, (311989/1000000)⟩, ⟨15, true, (286103/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [49, 75, 11, 30, 9, 76, 68], ⟨378, true, (15271/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [49, 74, 80, 31, 1, 23, 59], ⟨479, true, (47/320)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [49, 68, 84, 22, 10, 72], ⟨146, true, (53807/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [50, 69, 85, 23, 10, 70], ⟨156, true, (2503/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 1,8, true⟩, [51, 70, 86, 24, 10, 9], ⟨168, true, (23289/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [51, 4, 84, 17, 13, 75, 66], ⟨147, true, (99411/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,3, false⟩, [50, 57, 86, 88, 16, 35], ⟨36, true, (119111/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 7,8, false⟩, [51, 58, 87, 89, 86, 20, 57], ⟨678, true, (12833/125000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (12833/125000)⟩, ⟨36, true, (119111/1000000)⟩, ⟨147, true, (99411/500000)⟩, ⟨168, true, (23289/250000)⟩, ⟨156, true, (2503/25000)⟩, ⟨146, true, (53807/500000)⟩, ⟨479, true, (47/320)⟩, ⟨378, true, (15271/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [50, 6, 80, 83, 93, 23, 88], ⟨67, true, (49017/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [41, 1, 8, 73, 96, 94, 37], ⟨27, true, (25567/200000)⟩⟩, ⟨.polynomial 17, [0, 89, 83], ⟨28, true, (62767/200000)⟩⟩, ⟨.polynomial 18, [4, 93, 77], ⟨13, true, (305111/1000000)⟩⟩, ⟨.polynomial 19, [27, 94, 9], ⟨14, true, (170529/500000)⟩⟩, ⟨.polynomial 20, [96, 95, 9], ⟨15, true, (7153/25000)⟩⟩, ⟨.polynomial 21, [96, 5, 67], ⟨17, true, (142017/500000)⟩⟩, ⟨.polynomial 33, [97, 29, 10], ⟨18, true, (62429/200000)⟩⟩]
def state8 : List Endpoint := [⟨18, true, (62429/200000)⟩, ⟨17, true, (142017/500000)⟩, ⟨15, true, (7153/25000)⟩, ⟨14, true, (170529/500000)⟩, ⟨13, true, (305111/1000000)⟩, ⟨28, true, (62767/200000)⟩, ⟨27, true, (25567/200000)⟩, ⟨67, true, (49017/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨18, true, (62429/200000)⟩, ⟨17, true, (142017/500000)⟩, ⟨15, true, (7153/25000)⟩, ⟨14, true, (170529/500000)⟩, ⟨13, true, (305111/1000000)⟩, ⟨28, true, (62767/200000)⟩, ⟨27, true, (25567/200000)⟩, ⟨147, true, (99411/500000)⟩, ⟨479, true, (47/320)⟩, ⟨378, true, (15271/125000)⟩, ⟨129, true, (21109/100000)⟩, ⟨127, true, (106977/500000)⟩, ⟨128, true, (99/200)⟩, ⟨123, true, (1/5)⟩, ⟨178, true, (138041/1000000)⟩, ⟨39, true, (251633/1000000)⟩, ⟨368, false, (576649/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 10, 14, 15, 17, 18, 19, 20, 29, 45, 48, 51, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [53, 11, 7], ⟨124, true, (31611/62500)⟩⟩, ⟨.polynomial 23, [54, 51, 9], ⟨249, true, (2663/8000)⟩⟩, ⟨.polynomial 34, [45, 11, 16], ⟨138, true, (353209/1000000)⟩⟩, ⟨.polynomial 1, [7, 61, 18, 63, 26], ⟨36, true, (23893/200000)⟩⟩, ⟨.polynomial 2, [7, 48, 64, 52, 30], ⟨146, true, (13483/125000)⟩⟩, ⟨.polynomial 3, [7, 49, 65, 50, 31], ⟨156, true, (50061/500000)⟩⟩, ⟨.polynomial 35, [66, 3, 6, 50, 32], ⟨168, true, (18751/200000)⟩⟩, ⟨.polynomial 25, [10, 41, 66, 48, 31], ⟨149, true, (100269/1000000)⟩⟩]
def state9 : List Endpoint := [⟨149, true, (100269/1000000)⟩, ⟨168, true, (18751/200000)⟩, ⟨156, true, (50061/500000)⟩, ⟨146, true, (13483/125000)⟩, ⟨36, true, (23893/200000)⟩, ⟨138, true, (353209/1000000)⟩, ⟨249, true, (2663/8000)⟩, ⟨124, true, (31611/62500)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 4, [8, 42, 67, 43, 32], ⟨189, true, (5853/50000)⟩⟩, ⟨.polynomial 5, [8, 67, 1, 72, 7, 69, 28], ⟨46, true, (75853/500000)⟩⟩, ⟨.polynomial 6, [22, 68, 1, 73, 59, 70, 29], ⟨68, true, (143973/1000000)⟩⟩, ⟨.polynomial 8, [12, 63, 68, 10, 11, 64, 39], ⟨178, true, (37131/250000)⟩⟩, ⟨.polynomial 26, [16, 63, 55, 17, 13, 66, 32], ⟨37, true, (25013/250000)⟩⟩, ⟨.polynomial 27, [50, 17, 70, 61, 75, 56, 31], ⟨47, true, (55431/500000)⟩⟩, ⟨.polynomial 9, [10, 74, 58], ⟨13, true, (61093/200000)⟩⟩, ⟨.polynomial 28, [2, 72, 24], ⟨38, true, (15761/50000)⟩⟩]
def state10 : List Endpoint := [⟨38, true, (15761/50000)⟩, ⟨13, true, (61093/200000)⟩, ⟨47, true, (55431/500000)⟩, ⟨37, true, (25013/250000)⟩, ⟨178, true, (37131/250000)⟩, ⟨68, true, (143973/1000000)⟩, ⟨46, true, (75853/500000)⟩, ⟨189, true, (5853/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 10, [6, 76, 11], ⟨14, true, (35257/100000)⟩⟩, ⟨.polynomial 11, [78, 77, 11], ⟨15, true, (143061/500000)⟩⟩, ⟨.polynomial 12, [78, 7, 11], ⟨18, true, (41341/125000)⟩⟩, ⟨.polynomial 29, [62, 28, 7], ⟨138, true, (90923/250000)⟩⟩, ⟨.polynomial 13, [21, 37], ⟨127, true, (214899/1000000)⟩⟩, ⟨.polynomial 14, [4, 44], ⟨49, true, (203199/1000000)⟩⟩, ⟨.polynomial 36, [23, 45], ⟨79, true, (163699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [51, 76, 9, 29, 7, 77, 69], ⟨378, true, (122951/1000000)⟩⟩]
def state11 : List Endpoint := [⟨378, true, (122951/1000000)⟩, ⟨79, true, (163699/1000000)⟩, ⟨49, true, (203199/1000000)⟩, ⟨127, true, (214899/1000000)⟩, ⟨138, true, (90923/250000)⟩, ⟨18, true, (41341/125000)⟩, ⟨15, true, (143061/500000)⟩, ⟨14, true, (35257/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [51, 75, 81, 30, 2, 22, 60], ⟨479, true, (149563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [51, 69, 85, 21, 8, 73], ⟨146, true, (54743/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [52, 70, 86, 22, 8, 71], ⟨156, true, (100123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 1,8, true⟩, [53, 71, 87, 23, 8, 7], ⟨168, true, (97851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [53, 4, 85, 15, 11, 76, 67], ⟨147, true, (50499/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,3, false⟩, [52, 59, 87, 89, 14, 44], ⟨36, true, (119541/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 7,8, false⟩, [53, 60, 88, 90, 87, 18, 59], ⟨678, true, (52457/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [52, 6, 81, 84, 94, 21, 89], ⟨67, true, (24807/250000)⟩⟩]
def state12 : List Endpoint := [⟨67, true, (24807/250000)⟩, ⟨678, true, (52457/500000)⟩, ⟨36, true, (119541/1000000)⟩, ⟨147, true, (50499/250000)⟩, ⟨168, true, (97851/1000000)⟩, ⟨156, true, (100123/1000000)⟩, ⟨146, true, (54743/500000)⟩, ⟨479, true, (149563/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [48, 1, 8, 74, 97, 95, 37], ⟨27, true, (25723/200000)⟩⟩, ⟨.polynomial 37, [0, 19, 86], ⟨24, true, (332477/1000000)⟩⟩, ⟨.polynomial 17, [1, 91, 85], ⟨28, true, (62923/200000)⟩⟩, ⟨.polynomial 18, [5, 95, 79], ⟨13, true, (305541/1000000)⟩⟩, ⟨.polynomial 19, [26, 96, 10], ⟨14, true, (22137/62500)⟩⟩, ⟨.polynomial 20, [98, 97, 10], ⟨15, true, (286123/1000000)⟩⟩, ⟨.polynomial 21, [98, 6, 69], ⟨17, true, (71307/250000)⟩⟩, ⟨.polynomial 33, [99, 28, 11], ⟨18, true, (41853/125000)⟩⟩]
def state13 : List Endpoint := [⟨18, true, (41853/125000)⟩, ⟨17, true, (71307/250000)⟩, ⟨15, true, (286123/1000000)⟩, ⟨14, true, (22137/62500)⟩, ⟨13, true, (305541/1000000)⟩, ⟨28, true, (62923/200000)⟩, ⟨24, true, (332477/1000000)⟩, ⟨27, true, (25723/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨18, true, (41853/125000)⟩, ⟨17, true, (71307/250000)⟩, ⟨15, true, (286123/1000000)⟩, ⟨14, true, (22137/62500)⟩, ⟨13, true, (305541/1000000)⟩, ⟨28, true, (62923/200000)⟩, ⟨24, true, (332477/1000000)⟩, ⟨27, true, (25723/200000)⟩, ⟨147, true, (50499/250000)⟩, ⟨479, true, (149563/1000000)⟩, ⟨378, true, (122951/1000000)⟩, ⟨79, true, (163699/1000000)⟩, ⟨127, true, (214899/1000000)⟩, ⟨178, true, (37131/250000)⟩, ⟨129, true, (21109/100000)⟩, ⟨128, true, (99/200)⟩, ⟨123, true, (1/5)⟩, ⟨39, true, (251633/1000000)⟩, ⟨368, false, (576649/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 11, 15, 16, 17, 19, 28, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 22, [54, 12, 8], ⟨124, true, (101979/200000)⟩⟩, ⟨.polynomial 23, [55, 52, 10], ⟨249, true, (335563/1000000)⟩⟩, ⟨.polynomial 34, [46, 12, 15], ⟨138, true, (14579/40000)⟩⟩, ⟨.polynomial 1, [7, 62, 20, 64, 28], ⟨36, true, (119557/1000000)⟩⟩, ⟨.polynomial 2, [7, 49, 65, 53, 32], ⟨146, true, (54857/500000)⟩⟩, ⟨.polynomial 35, [66, 2, 5, 50, 33], ⟨168, true, (98539/1000000)⟩⟩, ⟨.polynomial 25, [9, 41, 66, 48, 32], ⟨149, true, (102119/1000000)⟩⟩, ⟨.polynomial 4, [7, 42, 67, 43, 33], ⟨189, true, (1879/15625)⟩⟩]
def state14 : List Endpoint := [⟨189, true, (1879/15625)⟩, ⟨149, true, (102119/1000000)⟩, ⟨168, true, (98539/1000000)⟩, ⟨146, true, (54857/500000)⟩, ⟨36, true, (119557/1000000)⟩, ⟨138, true, (14579/40000)⟩, ⟨249, true, (335563/1000000)⟩, ⟨124, true, (101979/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 5, [7, 67, 1, 72, 6, 69, 29], ⟨46, true, (30621/200000)⟩⟩, ⟨.polynomial 6, [24, 68, 1, 73, 59, 70, 30], ⟨68, true, (144489/1000000)⟩⟩, ⟨.polynomial 8, [11, 63, 68, 9, 10, 64, 40], ⟨178, true, (152297/1000000)⟩⟩, ⟨.polynomial 38, [11, 9, 3, 17, 71, 64, 35], ⟨89, true, (40681/200000)⟩⟩, ⟨.polynomial 39, [70, 10, 0, 66, 23, 65, 42], ⟨789, true, (94707/1000000)⟩⟩, ⟨.polynomial 26, [17, 65, 57, 18, 14, 68, 35], ⟨37, true, (100319/1000000)⟩⟩, ⟨.polynomial 27, [52, 18, 72, 63, 77, 58, 34], ⟨47, true, (2773/25000)⟩⟩, ⟨.polynomial 9, [11, 76, 60], ⟨13, true, (305557/1000000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (305557/1000000)⟩, ⟨47, true, (2773/25000)⟩, ⟨37, true, (100319/1000000)⟩, ⟨789, true, (94707/1000000)⟩, ⟨89, true, (40681/200000)⟩, ⟨178, true, (152297/1000000)⟩, ⟨68, true, (144489/1000000)⟩, ⟨46, true, (30621/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [2, 74, 26], ⟨38, true, (31627/100000)⟩⟩, ⟨.polynomial 10, [8, 78, 12], ⟨14, true, (355819/1000000)⟩⟩, ⟨.polynomial 12, [79, 8, 12], ⟨18, true, (84007/250000)⟩⟩, ⟨.polynomial 40, [71, 70, 6], ⟨289, true, (280707/1000000)⟩⟩, ⟨.polynomial 29, [64, 30, 9], ⟨138, true, (46031/125000)⟩⟩, ⟨.polynomial 13, [22, 40], ⟨127, true, (215803/1000000)⟩⟩, ⟨.polynomial 14, [4, 47], ⟨49, true, (12817/62500)⟩⟩, ⟨.polynomial 36, [24, 48], ⟨79, true, (164387/1000000)⟩⟩]
def state16 : List Endpoint := [⟨79, true, (164387/1000000)⟩, ⟨49, true, (12817/62500)⟩, ⟨127, true, (215803/1000000)⟩, ⟨138, true, (46031/125000)⟩, ⟨289, true, (280707/1000000)⟩, ⟨18, true, (84007/250000)⟩, ⟨14, true, (355819/1000000)⟩, ⟨38, true, (31627/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [54, 78, 9, 31, 7, 79, 71], ⟨378, true, (30773/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [54, 77, 83, 32, 7, 24, 65], ⟨147, true, (8113/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [55, 78, 84, 33, 3, 24, 63], ⟨479, true, (1503/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [55, 72, 88, 23, 9, 76], ⟨146, true, (13743/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 1,8, true⟩, [56, 73, 89, 24, 9, 7], ⟨168, true, (2481/25000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 0,3, false⟩, [54, 60, 88, 90, 13, 46], ⟨36, true, (119561/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 7,8, false⟩, [55, 61, 89, 91, 88, 19, 17], ⟨678, true, (10609/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [54, 4, 82, 85, 95, 22, 90], ⟨67, true, (99377/1000000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (99377/1000000)⟩, ⟨678, true, (10609/100000)⟩, ⟨36, true, (119561/1000000)⟩, ⟨168, true, (2481/25000)⟩, ⟨146, true, (13743/125000)⟩, ⟨479, true, (1503/10000)⟩, ⟨147, true, (8113/40000)⟩, ⟨378, true, (30773/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [50, 1, 7, 75, 98, 96, 37], ⟨27, true, (128741/1000000)⟩⟩, ⟨.polynomial 37, [0, 18, 87], ⟨24, true, (332661/1000000)⟩⟩, ⟨.polynomial 17, [1, 92, 86], ⟨28, true, (314741/1000000)⟩⟩, ⟨.polynomial 18, [5, 96, 80], ⟨13, true, (305561/1000000)⟩⟩, ⟨.polynomial 19, [27, 97, 8], ⟨14, true, (356049/1000000)⟩⟩, ⟨.polynomial 21, [98, 5, 69], ⟨17, true, (285377/1000000)⟩⟩, ⟨.polynomial 33, [99, 28, 9], ⟨18, true, (336729/1000000)⟩⟩, ⟨.polynomial 22, [93, 17, 13], ⟨124, true, (127907/250000)⟩⟩]
def state18 : List Endpoint := [⟨124, true, (127907/250000)⟩, ⟨18, true, (336729/1000000)⟩, ⟨17, true, (285377/1000000)⟩, ⟨14, true, (356049/1000000)⟩, ⟨13, true, (305561/1000000)⟩, ⟨28, true, (314741/1000000)⟩, ⟨24, true, (332661/1000000)⟩, ⟨27, true, (128741/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨124, true, (127907/250000)⟩, ⟨18, true, (336729/1000000)⟩, ⟨17, true, (285377/1000000)⟩, ⟨14, true, (356049/1000000)⟩, ⟨13, true, (305561/1000000)⟩, ⟨28, true, (314741/1000000)⟩, ⟨24, true, (332661/1000000)⟩, ⟨27, true, (128741/1000000)⟩, ⟨479, true, (1503/10000)⟩, ⟨378, true, (30773/250000)⟩, ⟨79, true, (164387/1000000)⟩, ⟨289, true, (280707/1000000)⟩, ⟨178, true, (152297/1000000)⟩, ⟨15, true, (286123/1000000)⟩, ⟨129, true, (21109/100000)⟩, ⟨128, true, (99/200)⟩, ⟨123, true, (1/5)⟩, ⟨39, true, (251633/1000000)⟩, ⟨368, false, (576649/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 13, 15, 16, 20, 29, 42, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [53, 50, 8], ⟨249, true, (3363/10000)⟩⟩, ⟨.polynomial 34, [45, 10, 13], ⟨138, true, (368389/1000000)⟩⟩, ⟨.polynomial 1, [6, 60, 19, 62, 27], ⟨36, true, (59781/500000)⟩⟩, ⟨.polynomial 2, [6, 48, 63, 52, 31], ⟨146, true, (13747/125000)⟩⟩, ⟨.polynomial 35, [64, 2, 5, 49, 32], ⟨168, true, (99359/1000000)⟩⟩, ⟨.polynomial 25, [8, 40, 64, 47, 31], ⟨149, true, (102381/1000000)⟩⟩, ⟨.polynomial 4, [7, 41, 65, 42, 32], ⟨189, true, (30131/250000)⟩⟩, ⟨.polynomial 5, [7, 65, 1, 70, 6, 67, 28], ⟨46, true, (76773/500000)⟩⟩]
def state19 : List Endpoint := [⟨46, true, (76773/500000)⟩, ⟨189, true, (30131/250000)⟩, ⟨149, true, (102381/1000000)⟩, ⟨168, true, (99359/1000000)⟩, ⟨146, true, (13747/125000)⟩, ⟨36, true, (59781/500000)⟩, ⟨138, true, (368389/1000000)⟩, ⟨249, true, (3363/10000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 6, [23, 66, 1, 71, 19, 68, 29], ⟨68, true, (144809/1000000)⟩⟩, ⟨.polynomial 8, [11, 61, 66, 9, 10, 62, 39], ⟨178, true, (152807/1000000)⟩⟩, ⟨.polynomial 38, [11, 9, 3, 16, 69, 62, 34], ⟨89, true, (40909/200000)⟩⟩, ⟨.polynomial 39, [68, 10, 0, 64, 21, 63, 41], ⟨789, true, (95053/1000000)⟩⟩, ⟨.polynomial 26, [16, 63, 56, 17, 14, 66, 34], ⟨37, true, (100351/1000000)⟩⟩, ⟨.polynomial 27, [51, 17, 70, 62, 75, 57, 33], ⟨47, true, (110923/1000000)⟩⟩, ⟨.polynomial 9, [11, 74, 59], ⟨13, true, (152781/500000)⟩⟩, ⟨.polynomial 28, [2, 72, 24], ⟨38, true, (316443/1000000)⟩⟩]
def state20 : List Endpoint := [⟨38, true, (316443/1000000)⟩, ⟨13, true, (152781/500000)⟩, ⟨47, true, (110923/1000000)⟩, ⟨37, true, (100351/1000000)⟩, ⟨789, true, (95053/1000000)⟩, ⟨89, true, (40909/200000)⟩, ⟨178, true, (152807/1000000)⟩, ⟨68, true, (144809/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 10, [8, 76, 12], ⟨14, true, (178261/500000)⟩⟩, ⟨.polynomial 12, [77, 8, 12], ⟨18, true, (21073/62500)⟩⟩, ⟨.polynomial 40, [69, 68, 6], ⟨289, true, (281053/1000000)⟩⟩, ⟨.polynomial 29, [63, 28, 9], ⟨138, true, (368899/1000000)⟩⟩, ⟨.polynomial 13, [22, 39], ⟨127, true, (43183/200000)⟩⟩, ⟨.polynomial 14, [4, 46], ⟨49, true, (205477/1000000)⟩⟩, ⟨.polynomial 36, [24, 47], ⟨79, true, (164473/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [53, 76, 9, 30, 7, 77, 70], ⟨378, true, (30779/250000)⟩⟩]
def state21 : List Endpoint := [⟨378, true, (30779/250000)⟩, ⟨79, true, (164473/1000000)⟩, ⟨49, true, (205477/1000000)⟩, ⟨127, true, (43183/200000)⟩, ⟨138, true, (368899/1000000)⟩, ⟨289, true, (281053/1000000)⟩, ⟨18, true, (21073/62500)⟩, ⟨14, true, (178261/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [53, 75, 81, 31, 7, 24, 64], ⟨147, true, (101609/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [54, 76, 82, 32, 3, 24, 62], ⟨479, true, (37621/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [54, 71, 86, 23, 9, 75], ⟨146, true, (110043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 1,8, true⟩, [55, 72, 87, 24, 9, 7], ⟨168, true, (24873/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 7,8, false⟩, [53, 59, 86, 88, 85, 18, 16], ⟨678, true, (106273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [52, 3, 79, 82, 92, 21, 87], ⟨67, true, (3107/31250)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [48, 1, 6, 73, 95, 93, 35], ⟨27, true, (128761/1000000)⟩⟩, ⟨.polynomial 37, [0, 17, 84], ⟨24, true, (83171/250000)⟩⟩]
def state22 : List Endpoint := [⟨24, true, (83171/250000)⟩, ⟨27, true, (128761/1000000)⟩, ⟨67, true, (3107/31250)⟩, ⟨678, true, (106273/1000000)⟩, ⟨168, true, (24873/250000)⟩, ⟨146, true, (110043/1000000)⟩, ⟨479, true, (37621/250000)⟩, ⟨147, true, (101609/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 17, [1, 89, 83], ⟨28, true, (314761/1000000)⟩⟩, ⟨.polynomial 19, [25, 93, 6], ⟨14, true, (356589/1000000)⟩⟩, ⟨.polynomial 21, [94, 4, 66], ⟨17, true, (17839/62500)⟩⟩, ⟨.polynomial 33, [95, 26, 7], ⟨18, true, (337301/1000000)⟩⟩, ⟨.polynomial 22, [89, 15, 11], ⟨124, true, (512133/1000000)⟩⟩, ⟨.polynomial 23, [90, 87, 11], ⟨249, true, (84121/250000)⟩⟩, ⟨.polynomial 34, [82, 14, 28], ⟨138, true, (368923/1000000)⟩⟩, ⟨.polynomial 2, [5, 84, 99, 88, 67], ⟨146, true, (27513/250000)⟩⟩]
def state23 : List Endpoint := [⟨146, true, (27513/250000)⟩, ⟨138, true, (368923/1000000)⟩, ⟨249, true, (84121/250000)⟩, ⟨124, true, (512133/1000000)⟩, ⟨18, true, (337301/1000000)⟩, ⟨17, true, (17839/62500)⟩, ⟨14, true, (356589/1000000)⟩, ⟨28, true, (314761/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨146, true, (27513/250000)⟩, ⟨138, true, (368923/1000000)⟩, ⟨249, true, (84121/250000)⟩, ⟨124, true, (512133/1000000)⟩, ⟨18, true, (337301/1000000)⟩, ⟨17, true, (17839/62500)⟩, ⟨14, true, (356589/1000000)⟩, ⟨28, true, (314761/1000000)⟩, ⟨24, true, (83171/250000)⟩, ⟨27, true, (128761/1000000)⟩, ⟨378, true, (30779/250000)⟩, ⟨79, true, (164473/1000000)⟩, ⟨289, true, (281053/1000000)⟩, ⟨13, true, (152781/500000)⟩, ⟨47, true, (110923/1000000)⟩, ⟨36, true, (59781/500000)⟩, ⟨15, true, (286123/1000000)⟩, ⟨129, true, (21109/100000)⟩, ⟨128, true, (99/200)⟩, ⟨123, true, (1/5)⟩, ⟨368, false, (576649/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 21, 25, 26, 37, 53, 54, 55, 56, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 35, [61, 1, 4, 46, 29], ⟨168, true, (49757/500000)⟩⟩, ⟨.polynomial 25, [7, 37, 61, 44, 28], ⟨149, true, (102457/1000000)⟩⟩, ⟨.polynomial 4, [6, 38, 62, 39, 29], ⟨189, true, (24121/200000)⟩⟩, ⟨.polynomial 5, [6, 62, 1, 67, 5, 64, 25], ⟨46, true, (15367/100000)⟩⟩, ⟨.polynomial 6, [22, 63, 1, 68, 16, 65, 26], ⟨68, true, (72439/500000)⟩⟩, ⟨.polynomial 8, [10, 58, 63, 8, 9, 59, 36], ⟨178, true, (152959/1000000)⟩⟩, ⟨.polynomial 38, [10, 8, 3, 14, 66, 59, 31], ⟨89, true, (204869/1000000)⟩⟩, ⟨.polynomial 39, [65, 9, 0, 61, 18, 60, 38], ⟨789, true, (95133/1000000)⟩⟩]
def state24 : List Endpoint := [⟨789, true, (95133/1000000)⟩, ⟨89, true, (204869/1000000)⟩, ⟨178, true, (152959/1000000)⟩, ⟨68, true, (72439/500000)⟩, ⟨46, true, (15367/100000)⟩, ⟨189, true, (24121/200000)⟩, ⟨149, true, (102457/1000000)⟩, ⟨168, true, (49757/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 26, [21, 60, 53, 15, 13, 63, 31], ⟨37, true, (100359/1000000)⟩⟩, ⟨.polynomial 28, [0, 67, 19], ⟨38, true, (12659/40000)⟩⟩, ⟨.polynomial 10, [6, 71, 10], ⟨14, true, (178361/500000)⟩⟩, ⟨.polynomial 12, [72, 6, 10], ⟨18, true, (21087/62500)⟩⟩, ⟨.polynomial 40, [64, 63, 4], ⟨289, true, (281133/1000000)⟩⟩, ⟨.polynomial 29, [58, 23, 7], ⟨138, true, (14763/40000)⟩⟩, ⟨.polynomial 13, [19, 35], ⟨127, true, (215951/1000000)⟩⟩, ⟨.polynomial 14, [4, 41], ⟨49, true, (25699/125000)⟩⟩]
def state25 : List Endpoint := [⟨49, true, (25699/125000)⟩, ⟨127, true, (215951/1000000)⟩, ⟨138, true, (14763/40000)⟩, ⟨289, true, (281133/1000000)⟩, ⟨18, true, (21087/62500)⟩, ⟨14, true, (178361/500000)⟩, ⟨38, true, (12659/40000)⟩, ⟨37, true, (100359/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 36, [21, 42], ⟨79, true, (329/2000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [48, 71, 31, 26, 7, 72, 65], ⟨378, true, (1539/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [48, 70, 76, 27, 7, 21, 59], ⟨147, true, (50833/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [49, 71, 77, 28, 3, 21, 57], ⟨479, true, (150533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [49, 66, 81, 35, 9, 70], ⟨146, true, (110071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 1,8, true⟩, [50, 67, 82, 36, 9, 7], ⟨168, true, (99549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [50, 4, 80, 13, 38, 69, 59], ⟨157, true, (29717/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 7,8, false⟩, [49, 55, 82, 84, 81, 17, 15], ⟨678, true, (106323/1000000)⟩⟩]
def state26 : List Endpoint := [⟨678, true, (106323/1000000)⟩, ⟨157, true, (29717/125000)⟩, ⟨168, true, (99549/1000000)⟩, ⟨146, true, (110071/1000000)⟩, ⟨479, true, (150533/1000000)⟩, ⟨147, true, (50833/250000)⟩, ⟨378, true, (1539/12500)⟩, ⟨79, true, (329/2000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [48, 4, 75, 78, 88, 20, 83], ⟨67, true, (99437/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [45, 1, 7, 69, 91, 89, 32], ⟨27, true, (32191/250000)⟩⟩, ⟨.polynomial 37, [0, 40, 80], ⟨24, true, (332687/1000000)⟩⟩, ⟨.polynomial 17, [1, 85, 79], ⟨28, true, (78691/250000)⟩⟩, ⟨.polynomial 19, [24, 89, 7], ⟨14, true, (356741/1000000)⟩⟩, ⟨.polynomial 21, [90, 4, 62], ⟨17, true, (285437/1000000)⟩⟩, ⟨.polynomial 33, [91, 25, 8], ⟨18, true, (337427/1000000)⟩⟩, ⟨.polynomial 22, [85, 16, 12], ⟨124, true, (512283/1000000)⟩⟩]
def state27 : List Endpoint := [⟨124, true, (512283/1000000)⟩, ⟨18, true, (337427/1000000)⟩, ⟨17, true, (285437/1000000)⟩, ⟨14, true, (356741/1000000)⟩, ⟨28, true, (78691/250000)⟩, ⟨24, true, (332687/1000000)⟩, ⟨27, true, (32191/250000)⟩, ⟨67, true, (99437/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨124, true, (512283/1000000)⟩, ⟨18, true, (337427/1000000)⟩, ⟨17, true, (285437/1000000)⟩, ⟨14, true, (356741/1000000)⟩, ⟨28, true, (78691/250000)⟩, ⟨24, true, (332687/1000000)⟩, ⟨27, true, (32191/250000)⟩, ⟨157, true, (29717/125000)⟩, ⟨479, true, (150533/1000000)⟩, ⟨378, true, (1539/12500)⟩, ⟨79, true, (329/2000)⟩, ⟨289, true, (281133/1000000)⟩, ⟨178, true, (152959/1000000)⟩, ⟨13, true, (152781/500000)⟩, ⟨47, true, (110923/1000000)⟩, ⟨36, true, (59781/500000)⟩, ⟨129, true, (21109/100000)⟩, ⟨128, true, (99/200)⟩, ⟨123, true, (1/5)⟩, ⟨368, false, (576649/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 9, 12, 14, 15, 19, 26, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 23, [51, 48, 8], ⟨249, true, (336533/1000000)⟩⟩, ⟨.polynomial 34, [44, 10, 13], ⟨138, true, (369079/1000000)⟩⟩, ⟨.polynomial 2, [5, 46, 60, 49, 29], ⟨146, true, (55037/500000)⟩⟩, ⟨.polynomial 35, [61, 1, 4, 47, 30], ⟨168, true, (49777/500000)⟩⟩, ⟨.polynomial 25, [7, 38, 61, 45, 30], ⟨149, true, (102479/1000000)⟩⟩, ⟨.polynomial 4, [6, 39, 62, 40, 31], ⟨189, true, (120623/1000000)⟩⟩, ⟨.polynomial 5, [6, 62, 1, 67, 5, 64, 27], ⟨46, true, (76853/500000)⟩⟩, ⟨.polynomial 6, [24, 63, 1, 68, 18, 65, 28], ⟨68, true, (144893/1000000)⟩⟩]
def state28 : List Endpoint := [⟨68, true, (144893/1000000)⟩, ⟨46, true, (76853/500000)⟩, ⟨189, true, (120623/1000000)⟩, ⟨149, true, (102479/1000000)⟩, ⟨168, true, (49777/500000)⟩, ⟨146, true, (55037/500000)⟩, ⟨138, true, (369079/1000000)⟩, ⟨249, true, (336533/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 8, [10, 58, 63, 8, 9, 59, 37], ⟨178, true, (76499/500000)⟩⟩, ⟨.polynomial 38, [10, 8, 3, 14, 66, 59, 33], ⟨89, true, (204943/1000000)⟩⟩, ⟨.polynomial 39, [65, 9, 0, 61, 20, 60, 39], ⟨789, true, (95153/1000000)⟩⟩, ⟨.polynomial 26, [24, 60, 54, 15, 13, 63, 33], ⟨37, true, (100361/1000000)⟩⟩, ⟨.polynomial 28, [0, 67, 21], ⟨38, true, (316481/1000000)⟩⟩, ⟨.polynomial 10, [6, 71, 10], ⟨14, true, (17839/50000)⟩⟩, ⟨.polynomial 12, [72, 6, 10], ⟨18, true, (337447/1000000)⟩⟩, ⟨.polynomial 40, [64, 63, 4], ⟨289, true, (281153/1000000)⟩⟩]
def state29 : List Endpoint := [⟨289, true, (281153/1000000)⟩, ⟨18, true, (337447/1000000)⟩, ⟨14, true, (17839/50000)⟩, ⟨38, true, (316481/1000000)⟩, ⟨37, true, (100361/1000000)⟩, ⟨789, true, (95153/1000000)⟩, ⟨89, true, (204943/1000000)⟩, ⟨178, true, (76499/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 29, [59, 25, 7], ⟨138, true, (184559/500000)⟩⟩, ⟨.polynomial 13, [19, 37], ⟨127, true, (215961/1000000)⟩⟩, ⟨.polynomial 14, [4, 43], ⟨49, true, (329/1600)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [48, 70, 33, 25, 6, 71, 64], ⟨378, true, (123121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [48, 69, 75, 26, 6, 20, 59], ⟨147, true, (101683/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [49, 70, 76, 27, 2, 20, 57], ⟨479, true, (75273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [49, 66, 80, 37, 8, 69], ⟨146, true, (110079/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 1,8, true⟩, [50, 67, 81, 38, 8, 6], ⟨168, true, (99563/1000000)⟩⟩]
def state30 : List Endpoint := [⟨168, true, (99563/1000000)⟩, ⟨146, true, (110079/1000000)⟩, ⟨479, true, (75273/500000)⟩, ⟨147, true, (101683/500000)⟩, ⟨378, true, (123121/1000000)⟩, ⟨49, true, (329/1600)⟩, ⟨127, true, (215961/1000000)⟩, ⟨138, true, (184559/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 7,8, false⟩, [49, 54, 80, 82, 79, 15, 13], ⟨678, true, (3323/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [48, 3, 73, 76, 86, 18, 81], ⟨67, true, (99441/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [45, 1, 6, 68, 89, 87, 30], ⟨27, true, (25753/200000)⟩⟩, ⟨.polynomial 37, [0, 41, 78], ⟨24, true, (20793/62500)⟩⟩, ⟨.polynomial 17, [1, 83, 77], ⟨28, true, (62953/200000)⟩⟩, ⟨.polynomial 19, [22, 87, 6], ⟨14, true, (71357/200000)⟩⟩, ⟨.polynomial 21, [88, 4, 61], ⟨17, true, (285441/1000000)⟩⟩, ⟨.polynomial 33, [89, 23, 7], ⟨18, true, (21091/62500)⟩⟩]
def state31 : List Endpoint := [⟨18, true, (21091/62500)⟩, ⟨17, true, (285441/1000000)⟩, ⟨14, true, (71357/200000)⟩, ⟨28, true, (62953/200000)⟩, ⟨24, true, (20793/62500)⟩, ⟨27, true, (25753/200000)⟩, ⟨67, true, (99441/1000000)⟩, ⟨678, true, (3323/31250)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨18, true, (21091/62500)⟩, ⟨17, true, (285441/1000000)⟩, ⟨14, true, (71357/200000)⟩, ⟨28, true, (62953/200000)⟩, ⟨24, true, (20793/62500)⟩, ⟨27, true, (25753/200000)⟩, ⟨479, true, (75273/500000)⟩, ⟨147, true, (101683/500000)⟩, ⟨378, true, (123121/1000000)⟩, ⟨127, true, (215961/1000000)⟩, ⟨289, true, (281153/1000000)⟩, ⟨178, true, (76499/500000)⟩, ⟨157, true, (29717/125000)⟩, ⟨13, true, (152781/500000)⟩, ⟨36, true, (59781/500000)⟩, ⟨129, true, (21109/100000)⟩, ⟨128, true, (99/200)⟩, ⟨123, true, (1/5)⟩, ⟨12, false, (249/1000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 10, 11, 12, 14, 16, 23, 39, 45, 47, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 22, [48, 9, 7], ⟨124, true, (512327/1000000)⟩⟩, ⟨.polynomial 23, [49, 46, 7], ⟨249, true, (168273/500000)⟩⟩, ⟨.polynomial 34, [42, 10, 13], ⟨138, true, (369119/1000000)⟩⟩, ⟨.polynomial 41, [53, 18, 20, 1, 24], ⟨239, true, (99191/1000000)⟩⟩, ⟨.polynomial 2, [6, 45, 58, 48, 28], ⟨146, true, (344/3125)⟩⟩, ⟨.polynomial 35, [59, 2, 5, 46, 29], ⟨168, true, (24891/250000)⟩⟩, ⟨.polynomial 25, [8, 37, 59, 44, 29], ⟨149, true, (20497/200000)⟩⟩, ⟨.polynomial 4, [7, 38, 60, 39, 30], ⟨189, true, (120627/1000000)⟩⟩]
def state32 : List Endpoint := [⟨189, true, (120627/1000000)⟩, ⟨149, true, (20497/200000)⟩, ⟨168, true, (24891/250000)⟩, ⟨146, true, (344/3125)⟩, ⟨239, true, (99191/1000000)⟩, ⟨138, true, (369119/1000000)⟩, ⟨249, true, (168273/500000)⟩, ⟨124, true, (512327/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 5, [7, 60, 1, 65, 6, 62, 27], ⟨46, true, (38429/250000)⟩⟩, ⟨.polynomial 6, [25, 61, 1, 66, 19, 63, 28], ⟨68, true, (144897/1000000)⟩⟩, ⟨.polynomial 8, [11, 57, 61, 9, 10, 58, 36], ⟨178, true, (9563/62500)⟩⟩, ⟨.polynomial 10, [2, 65, 6], ⟨14, true, (89199/250000)⟩⟩, ⟨.polynomial 12, [66, 2, 6], ⟨18, true, (337461/1000000)⟩⟩, ⟨.polynomial 29, [53, 21, 2], ⟨138, true, (369129/1000000)⟩⟩, ⟨.polynomial 13, [15, 32], ⟨127, true, (53991/250000)⟩⟩, ⟨.polynomial 14, [3, 37], ⟨49, true, (41127/200000)⟩⟩]
def state33 : List Endpoint := [⟨49, true, (41127/200000)⟩, ⟨127, true, (53991/250000)⟩, ⟨138, true, (369129/1000000)⟩, ⟨18, true, (337461/1000000)⟩, ⟨14, true, (89199/250000)⟩, ⟨178, true, (9563/62500)⟩, ⟨68, true, (144897/1000000)⟩, ⟨46, true, (38429/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 36, [17, 38], ⟨79, true, (16451/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [42, 63, 68, 22, 5, 16, 53], ⟨147, true, (12711/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [43, 64, 69, 23, 2, 16, 51], ⟨479, true, (3011/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [43, 60, 73, 33, 7, 63], ⟨146, true, (110081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 1,8, true⟩, [44, 61, 74, 34, 7, 6], ⟨168, true, (49783/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,3, false⟩, [43, 48, 73, 75, 80, 38, 17], ⟨236, true, (14661/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,4, false⟩, [44, 49, 74, 76, 26, 21, 20], ⟨246, true, (186031/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,6, true⟩, [43, 4, 68, 71, 80, 14, 75], ⟨67, true, (49721/500000)⟩⟩]
def state34 : List Endpoint := [⟨67, true, (49721/500000)⟩, ⟨246, true, (186031/500000)⟩, ⟨236, true, (14661/125000)⟩, ⟨168, true, (49783/500000)⟩, ⟨146, true, (110081/1000000)⟩, ⟨479, true, (3011/20000)⟩, ⟨147, true, (12711/62500)⟩, ⟨79, true, (16451/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 19, [15, 78, 4], ⟨14, true, (356797/1000000)⟩⟩, ⟨.polynomial 21, [79, 1, 53], ⟨17, true, (142721/500000)⟩⟩, ⟨.polynomial 33, [80, 16, 5], ⟨18, true, (337463/1000000)⟩⟩, ⟨.polynomial 22, [75, 12, 9], ⟨124, true, (25617/50000)⟩⟩, ⟨.polynomial 23, [76, 73, 9], ⟨249, true, (6731/20000)⟩⟩, ⟨.polynomial 2, [4, 70, 83, 73, 53], ⟨146, true, (55041/500000)⟩⟩, ⟨.polynomial 25, [5, 61, 83, 68, 53], ⟨149, true, (51243/500000)⟩⟩, ⟨.polynomial 4, [4, 62, 84, 63, 54], ⟨189, true, (30157/250000)⟩⟩]
def state35 : List Endpoint := [⟨189, true, (30157/250000)⟩, ⟨149, true, (51243/500000)⟩, ⟨146, true, (55041/500000)⟩, ⟨249, true, (6731/20000)⟩, ⟨124, true, (25617/50000)⟩, ⟨18, true, (337463/1000000)⟩, ⟨17, true, (142721/500000)⟩, ⟨14, true, (356797/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨189, true, (30157/250000)⟩, ⟨149, true, (51243/500000)⟩, ⟨146, true, (55041/500000)⟩, ⟨249, true, (6731/20000)⟩, ⟨124, true, (25617/50000)⟩, ⟨18, true, (337463/1000000)⟩, ⟨17, true, (142721/500000)⟩, ⟨67, true, (49721/500000)⟩, ⟨246, true, (186031/500000)⟩, ⟨236, true, (14661/125000)⟩, ⟨79, true, (16451/100000)⟩, ⟨28, true, (62953/200000)⟩, ⟨24, true, (20793/62500)⟩, ⟨27, true, (25753/200000)⟩, ⟨378, true, (123121/1000000)⟩, ⟨157, true, (29717/125000)⟩, ⟨13, true, (152781/500000)⟩, ⟨128, true, (99/200)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 15, 35, 36, 37, 40, 44, 45, 48, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 66, 67, 69, 70, 71, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 5, [4, 43, 1, 48, 3, 45, 18], ⟨46, true, (153719/1000000)⟩⟩, ⟨.polynomial 8, [7, 40, 43, 5, 6, 41, 24], ⟨178, true, (153011/1000000)⟩⟩, ⟨.polynomial 38, [7, 5, 2, 14, 46, 41, 21], ⟨89, true, (102483/500000)⟩⟩, ⟨.polynomial 39, [45, 6, 0, 43, 13, 42, 26], ⟨789, true, (2379/25000)⟩⟩, ⟨.polynomial 10, [3, 49, 6], ⟨14, true, (356801/1000000)⟩⟩, ⟨.polynomial 40, [43, 42, 1], ⟨289, true, (7029/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [28, 44, 48, 19, 5, 14, 36], ⟨467, true, (1479/10000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 6, 2,8, false⟩, [27, 31, 50, 52, 18, 24, 1], ⟨268, true, (20891/62500)⟩⟩]
def state36 : List Endpoint := [⟨268, true, (20891/62500)⟩, ⟨467, true, (1479/10000)⟩, ⟨289, true, (7029/25000)⟩, ⟨14, true, (356801/1000000)⟩, ⟨789, true, (2379/25000)⟩, ⟨89, true, (102483/500000)⟩, ⟨178, true, (153011/1000000)⟩, ⟨46, true, (153719/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,9,1), 6, 7,8, false⟩, [28, 32, 51, 53, 50, 6, 4], ⟨678, true, (5317/50000)⟩⟩, ⟨.polynomial 42, [45, 42, 2], ⟨346, true, (3339/10000)⟩⟩, ⟨.polynomial 25, [5, 38, 54, 42, 31], ⟨149, true, (102487/1000000)⟩⟩]
def state37 : List Endpoint := [⟨149, true, (102487/1000000)⟩, ⟨346, true, (3339/10000)⟩, ⟨678, true, (5317/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-152781/500000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-356801/1000000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-99/200),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-102487/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-14661/125000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-142721/500000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-29717/125000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-153011/1000000),[])]
def factor15 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-3339/10000),[])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-49721/500000),[])]
def factor17 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-5317/50000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-20891/62500),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor30 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,3,8) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor33 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-62953/200000),[])]
def factor35 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor39 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-123121/1000000),[])]
def factor41 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (152781/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((152781/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (356801/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((356801/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (99/200)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((99/200):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (102487/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((102487/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (14661/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((14661/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (142721/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((142721/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (29717/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((29717/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (153011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((153011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (3339/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((3339/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (49721/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((49721/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (5317/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((5317/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (20891/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((20891/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation32.terms (by simpa [CoordinateRelation32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (62953/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((62953/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (123121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((123121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((128039/1000000),(137351/500000)), ((28071/200000),(264749/500000)), ((82487/125000),(792921/1000000)), ((614193/1000000),(197661/250000)), ((706567/1000000),(828407/1000000)), ((176963/250000),(154287/200000)), ((28909/200000),(98993/500000)), ((461527/1000000),(513519/1000000)), ((476781/1000000),(792921/1000000)), ((71257/500000),(196301/500000)), ((923877/1000000),1), ((341541/1000000),(64749/125000)), ((210761/500000),(271681/500000)), ((476007/500000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((76029/125000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((607151/1000000),1), ((31/251),(31657/55000)), ((370523/1000000),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(131969/250000)⟩, ⟨0,5,true,(118031/250000)⟩, ⟨1,0,false,(259847/500000)⟩, ⟨1,5,true,(240153/500000)⟩, ⟨2,0,false,(48971/125000)⟩, ⟨2,5,true,(76029/125000)⟩, ⟨2,12,true,(370523/1000000)⟩, ⟨3,10,true,(607151/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(220/251)), ((155763/1000000),(204049/250000)), ((31/251),(220/251)), ((31/251),(220/251)), ((611627/1000000),1), ((31/251),(31657/55000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup1 : List Cut := [⟨4,10,true,(611627/1000000)⟩, ⟨5,13,true,(604919/1000000)⟩, ⟨6,4,true,(151977/250000)⟩, ⟨6,5,false,(204049/250000)⟩, ⟨6,13,true,(879949/1000000)⟩, ⟨7,7,true,(155763/1000000)⟩, ⟨8,7,false,(204049/250000)⟩, ⟨9,6,true,(134259/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(577987/1000000)), ((1481/6250),(585069/1000000)), ((412077/1000000),(220/251)), ((31/251),(282017/500000)), ((611627/1000000),1), ((31/251),(31657/55000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup2 : List Cut := [⟨10,6,false,(595281/1000000)⟩, ⟨10,7,false,(585069/1000000)⟩, ⟨11,9,false,(204049/250000)⟩, ⟨12,8,true,(412077/1000000)⟩, ⟨13,9,false,(782019/1000000)⟩, ⟨14,9,false,(282017/500000)⟩, ⟨15,6,false,(577987/1000000)⟩, ⟨16,7,true,(1481/6250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(284631/1000000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((134259/1000000),(228263/1000000)), ((461527/1000000),(585069/1000000)), ((412077/1000000),(220/251)), ((31/251),(540703/1000000)), ((611627/1000000),1), ((31/251),(31657/55000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup3 : List Cut := [⟨17,9,false,(540703/1000000)⟩, ⟨18,0,false,(192359/500000)⟩, ⟨18,6,false,(355459/1000000)⟩, ⟨18,7,true,(363869/1000000)⟩, ⟨19,0,false,(284631/1000000)⟩, ⟨19,6,false,(228263/1000000)⟩, ⟨19,7,true,(461527/1000000)⟩, ⟨19,12,true,(210761/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(284631/1000000)), ((31/251),(137439/250000)), ((151977/250000),(865741/1000000)), ((23343/55000),(197661/250000)), ((658907/1000000),(865741/1000000)), ((76029/125000),(204049/250000)), ((134259/1000000),(228263/1000000)), ((461527/1000000),(585069/1000000)), ((412077/1000000),(220/251)), ((31/251),(540703/1000000)), ((348543/500000),1), ((31/251),(31657/55000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup4 : List Cut := [⟨20,10,true,(348543/500000)⟩, ⟨21,3,false,(204049/250000)⟩, ⟨22,2,true,(151977/250000)⟩, ⟨23,1,false,(137439/250000)⟩, ⟨24,2,false,(865741/1000000)⟩, ⟨25,4,false,(865741/1000000)⟩, ⟨26,3,false,(197661/250000)⟩, ⟨27,4,true,(658907/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(284631/1000000)), ((139401/1000000),(264749/500000)), ((658907/1000000),(865741/1000000)), ((432257/1000000),(197661/250000)), ((658907/1000000),(865741/1000000)), ((84217/125000),(197661/250000)), ((134259/1000000),(228263/1000000)), ((461527/1000000),(115687/200000)), ((412077/1000000),(220/251)), ((31/251),(540703/1000000)), ((348543/500000),1), ((23569/100000),(31657/55000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup5 : List Cut := [⟨27,5,false,(197661/250000)⟩, ⟨28,1,true,(139401/1000000)⟩, ⟨29,5,true,(84217/125000)⟩, ⟨29,7,false,(115687/200000)⟩, ⟨30,1,false,(264749/500000)⟩, ⟨30,3,true,(432257/1000000)⟩, ⟨31,11,true,(23569/100000)⟩, ⟨32,2,true,(658907/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((128039/1000000),(284631/1000000)), ((28071/200000),(264749/500000)), ((658907/1000000),(792921/1000000)), ((614193/1000000),(197661/250000)), ((658907/1000000),(865741/1000000)), ((84217/125000),(197661/250000)), ((134259/1000000),(228263/1000000)), ((461527/1000000),(115687/200000)), ((412077/1000000),(220/251)), ((31/251),(540703/1000000)), ((923877/1000000),1), ((341541/1000000),(31657/55000)), ((210761/500000),(31657/55000)), ((879949/1000000),1)]
def cutGroup6 : List Cut := [⟨33,0,true,(128039/1000000)⟩, ⟨34,11,true,(341541/1000000)⟩, ⟨35,1,true,(28071/200000)⟩, ⟨36,3,true,(434541/1000000)⟩, ⟨37,3,true,(17989/40000)⟩, ⟨4,2,false,(792921/1000000)⟩, ⟨4,3,true,(614193/1000000)⟩, ⟨4,10,true,(923877/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((128039/1000000),(284631/1000000)), ((28071/200000),(264749/500000)), ((82487/125000),(792921/1000000)), ((614193/1000000),(197661/250000)), ((706567/1000000),(828407/1000000)), ((84217/125000),(154287/200000)), ((28909/200000),(228263/1000000)), ((461527/1000000),(115687/200000)), ((412077/1000000),(220/251)), ((31/251),(540703/1000000)), ((923877/1000000),1), ((341541/1000000),(64749/125000)), ((210761/500000),(271681/500000)), ((476007/500000),1)]
def cutGroup7 : List Cut := [⟨4,11,false,(64749/125000)⟩, ⟨38,4,false,(828407/1000000)⟩, ⟨6,4,true,(706567/1000000)⟩, ⟨6,5,false,(154287/200000)⟩, ⟨6,12,false,(271681/500000)⟩, ⟨6,13,true,(476007/500000)⟩, ⟨9,6,true,(28909/200000)⟩, ⟨10,2,true,(82487/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128039/1000000),(284631/1000000)), ((28071/200000),(264749/500000)), ((82487/125000),(792921/1000000)), ((614193/1000000),(197661/250000)), ((706567/1000000),(828407/1000000)), ((176963/250000),(154287/200000)), ((28909/200000),(98993/500000)), ((461527/1000000),(513519/1000000)), ((443649/1000000),(792921/1000000)), ((71257/500000),(101197/200000)), ((923877/1000000),1), ((341541/1000000),(64749/125000)), ((210761/500000),(271681/500000)), ((476007/500000),1)]
def cutGroup8 : List Cut := [⟨10,5,true,(176963/250000)⟩, ⟨10,6,false,(98993/500000)⟩, ⟨10,7,false,(513519/1000000)⟩, ⟨39,9,true,(71257/500000)⟩, ⟨40,8,false,(418919/500000)⟩, ⟨41,8,false,(792921/1000000)⟩, ⟨12,8,true,(443649/1000000)⟩, ⟨14,9,false,(101197/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨17,9,false,(196301/500000)⟩, ⟨42,8,true,(476781/1000000)⟩, ⟨18,0,false,(137351/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor19.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor19 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds false (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : False := by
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  exact coordinate_false p hs hstate37

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmmpp
