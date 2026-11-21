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

/-! The scalar contradiction of the HA/CR route rpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmpmp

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,0) true, Bracket.fact (7,5,8) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (5,7,0) false, Bracket.fact (6,4,2) false, Bracket.fact (6,4,0) false, Bracket.fact (6,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (1,7,4) true, Bracket.fact (3,6,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,5) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) false, Bracket.fact (2,4,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) false :: Bracket.fact (2,4,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) false hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,7,4) true) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,5) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .hull 5, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 3, .hull 4, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,5,8) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,4,2) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 5, .central true, .hull 4, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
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

def seeds : List Endpoint := [⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,1,6,8,9⟩
def clause : Clause := [[(1,[16, 89]), (-1,[18, 69]), (-1,[19, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(1,[13, 156]), (-1,[15, 136]), (-1,[16, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,3,6,8⟩
def clause : Clause := [[(1,[13, 168]), (-1,[16, 138]), (-1,[18, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨6,0,3,1,8⟩
def clause : Clause := [[(1,[36, 168]), (-1,[16, 368]), (-1,[68, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (1,[67, 168]), (-1,[68, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(-1,[18, 678]), (1,[68, 178]), (-1,[78, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(1,[68, 789]), (-1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 9 3 4 1 6
def clause : Clause := [[(-1,[134, 69]), (1,[146, 39]), (-1,[136, 49]), (-1,[346, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (-1,[158, 47]), (-1,[18, 457]), (1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (-1,[78]), (1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.supportPent (8,3,2,0,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (0,8,4,5,1) true (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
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
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,0,6,7,8⟩
def clause : Clause := [[(-1,[16, 178]), (1,[17, 168]), (-1,[18, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(1,[67, 138]), (-1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 6 0 5 8 9
def clause : Clause := [[(-1,[58, 169]), (-1,[589, 16]), (1,[89, 156]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.six 5 1 0 4 8 9
def clause : Clause := [[(-1,[48, 159]), (-1,[489, 15]), (-1,[89, 145]), (1,[49, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (8,4,5,6,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,6) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 8 4 5 1 true (66/125) (38/125) (351/1000) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,8,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,8,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (351/1000) (66/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,6,0) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 50, 48], ⟨156, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [5, 49, 17], ⟨68, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [6, 50, 47], ⟨168, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [50, 47, 49, 48, 6], ⟨16, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [55, 35, 0, 36, 14], ⟨156, true, (105703/1000000)⟩⟩, ⟨.polynomial 4, [1, 34, 52, 36, 15], ⟨168, true, (28287/200000)⟩⟩, ⟨.polynomial 5, [53, 25, 52, 26, 12], ⟨189, true, (122151/1000000)⟩⟩, ⟨.polynomial 6, [39, 22, 38, 26, 6], ⟨139, true, (1269/12500)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (1269/12500)⟩, ⟨189, true, (122151/1000000)⟩, ⟨168, true, (28287/200000)⟩, ⟨156, true, (105703/1000000)⟩, ⟨16, true, (103239/1000000)⟩, ⟨168, false, (380989/1000000)⟩, ⟨68, false, (566989/1000000)⟩, ⟨156, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [4, 35, 53, 39, 5], ⟨36, true, (71853/500000)⟩⟩, ⟨.polynomial 8, [5, 23, 54, 26, 6], ⟨67, true, (18661/200000)⟩⟩, ⟨.polynomial 9, [63, 30, 57, 34, 15], ⟨148, true, (128661/1000000)⟩⟩, ⟨.polynomial 10, [64, 29, 53, 35, 16], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 11, [59, 26, 55, 6, 10], ⟨178, true, (137031/1000000)⟩⟩, ⟨.polynomial 12, [58, 6, 55, 7, 17], ⟨689, true, (35123/200000)⟩⟩, ⟨.polynomial 13, [57, 0, 56, 28, 12], ⟨789, true, (71319/500000)⟩⟩, ⟨.polynomial 14, [64, 3, 57, 38, 22], ⟨589, true, (55607/500000)⟩⟩]
def state1 : List Endpoint := [⟨589, true, (55607/500000)⟩, ⟨789, true, (71319/500000)⟩, ⟨689, true, (35123/200000)⟩, ⟨178, true, (137031/1000000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨148, true, (128661/1000000)⟩, ⟨67, true, (18661/200000)⟩, ⟨36, true, (71853/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [52, 60, 47, 68, 51, 62, 24], ⟨146, true, (54427/500000)⟩⟩, ⟨.polynomial 16, [72, 9, 61, 53, 69, 48, 27], ⟨469, true, (7089/62500)⟩⟩, ⟨.polynomial 17, [68, 10, 62, 50, 67, 49, 28], ⟨569, true, (7089/62500)⟩⟩, ⟨.polynomial 18, [70, 40, 39, 73, 66, 44, 24], ⟨147, true, (121581/1000000)⟩⟩, ⟨.polynomial 19, [11, 16, 51], ⟨13, true, (67989/200000)⟩⟩, ⟨.polynomial 20, [76, 17, 4], ⟨14, true, (305093/1000000)⟩⟩, ⟨.polynomial 21, [77, 66, 4], ⟨49, true, (9357/31250)⟩⟩, ⟨.polynomial 22, [73, 19, 18], ⟨15, true, (150971/500000)⟩⟩]
def state2 : List Endpoint := [⟨15, true, (150971/500000)⟩, ⟨49, true, (9357/31250)⟩, ⟨14, true, (305093/1000000)⟩, ⟨13, true, (67989/200000)⟩, ⟨147, true, (121581/1000000)⟩, ⟨569, true, (7089/62500)⟩, ⟨469, true, (7089/62500)⟩, ⟨146, true, (54427/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [74, 68, 5], ⟨59, true, (9357/31250)⟩⟩, ⟨.polynomial 24, [21, 29, 19], ⟨68, false, (101663/200000)⟩⟩, ⟨.polynomial 25, [30, 69, 13], ⟨17, false, (261479/500000)⟩⟩, ⟨.polynomial 26, [17, 70, 41], ⟨68, true, (55861/200000)⟩⟩, ⟨.polynomial 27, [55, 2], ⟨38, true, (8773/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 2,4, true⟩, [39, 60, 25, 20, 42, 70, 31], ⟨246, false, (349281/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, true⟩, [40, 61, 26, 21, 41, 31], ⟨346, false, (91769/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, true⟩, [41, 62, 27, 22, 40, 31], ⟨368, false, (70743/125000)⟩⟩]
def state3 : List Endpoint := [⟨368, false, (70743/125000)⟩, ⟨346, false, (91769/125000)⟩, ⟨246, false, (349281/500000)⟩, ⟨38, true, (8773/62500)⟩, ⟨68, true, (55861/200000)⟩, ⟨17, false, (261479/500000)⟩, ⟨68, false, (101663/200000)⟩, ⟨59, true, (9357/31250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [42, 63, 28, 23, 88, 69, 58], ⟨456, true, (64371/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, false⟩, [43, 64, 29, 24, 11, 69], ⟨146, true, (5469/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, false⟩, [44, 65, 30, 25, 10, 66], ⟨156, true, (13617/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [41, 0, 31, 85, 89, 60, 15], ⟨467, true, (97027/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [9, 53, 26, 32, 83, 23], ⟨168, true, (37617/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [10, 54, 27, 33, 79, 30, 22], ⟨689, true, (227889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,3, false⟩, [42, 1, 10, 34, 17, 9], ⟨36, true, (7267/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [43, 2, 11, 35, 43], ⟨68, false, (249641/500000)⟩⟩]
def state4 : List Endpoint := [⟨68, false, (249641/500000)⟩, ⟨36, true, (7267/50000)⟩, ⟨689, true, (227889/1000000)⟩, ⟨168, true, (37617/250000)⟩, ⟨467, true, (97027/1000000)⟩, ⟨156, true, (13617/125000)⟩, ⟨146, true, (5469/50000)⟩, ⟨456, true, (64371/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨68, false, (249641/500000)⟩, ⟨36, true, (7267/50000)⟩, ⟨689, true, (227889/1000000)⟩, ⟨168, true, (37617/250000)⟩, ⟨467, true, (97027/1000000)⟩, ⟨146, true, (5469/50000)⟩, ⟨456, true, (64371/500000)⟩, ⟨368, false, (70743/125000)⟩, ⟨346, false, (91769/125000)⟩, ⟨246, false, (349281/500000)⟩, ⟨68, true, (55861/200000)⟩, ⟨59, true, (9357/31250)⟩, ⟨49, true, (9357/31250)⟩, ⟨589, true, (55607/500000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨148, true, (128661/1000000)⟩, ⟨67, true, (18661/200000)⟩, ⟨189, true, (122151/1000000)⟩, ⟨16, true, (103239/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 15, 17, 24, 28, 29, 30, 33, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 57, 59, 62, 63, 64, 66, 67, 68, 70, 71, 73, 74, 76, 78, 79, 80, 82, 83, 84, 86, 87, 90, 93, 94, 95, 96, 97, 98, 99] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [23, 3, 10, 18, 12, 36, 14], ⟨469, true, (135653/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,9, false⟩, [24, 4, 11, 19, 12, 36, 14], ⟨569, true, (68373/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [2, 34, 53, 18, 61, 8, 40], ⟨457, true, (56131/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,9, false⟩, [3, 35, 54, 19, 15, 2, 17], ⟨479, true, (145819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [4, 36, 55, 20, 15, 2, 17], ⟨579, true, (151027/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [5, 37, 56, 21, 59, 8], ⟨178, true, (9831/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [28, 8, 58, 16, 60, 59], ⟨16, true, (12909/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [16, 11, 54, 55, 56, 51, 47], ⟨378, true, (58881/500000)⟩⟩]
def state5 : List Endpoint := [⟨378, true, (58881/500000)⟩, ⟨16, true, (12909/125000)⟩, ⟨178, true, (9831/62500)⟩, ⟨579, true, (151027/1000000)⟩, ⟨479, true, (145819/1000000)⟩, ⟨457, true, (56131/500000)⟩, ⟨569, true, (68373/500000)⟩, ⟨469, true, (135653/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [16, 12, 49, 53, 70, 69, 68], ⟨27, true, (116561/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,1, false⟩, [16, 41, 1, 50, 55, 14, 24], ⟨147, true, (164317/1000000)⟩⟩, ⟨.polynomial 28, [64, 35], ⟨58, true, (183357/500000)⟩⟩, ⟨.polynomial 29, [67, 34], ⟨148, true, (25777/200000)⟩⟩, ⟨.polynomial 30, [3, 69, 60], ⟨24, true, (302561/1000000)⟩⟩, ⟨.polynomial 31, [14, 6, 56], ⟨13, true, (85403/250000)⟩⟩, ⟨.polynomial 32, [72, 66, 13], ⟨49, true, (321653/1000000)⟩⟩, ⟨.polynomial 33, [70, 67, 13], ⟨59, true, (161373/500000)⟩⟩]
def state6 : List Endpoint := [⟨59, true, (161373/500000)⟩, ⟨49, true, (321653/1000000)⟩, ⟨13, true, (85403/250000)⟩, ⟨24, true, (302561/1000000)⟩, ⟨148, true, (25777/200000)⟩, ⟨58, true, (183357/500000)⟩, ⟨147, true, (164317/1000000)⟩, ⟨27, true, (116561/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 1, [39, 9, 19], ⟨68, false, (499249/1000000)⟩⟩, ⟨.polynomial 1, [40, 10, 27], ⟨168, false, (92603/250000)⟩⟩, ⟨.polynomial 34, [41, 69, 12], ⟨17, false, (502693/1000000)⟩⟩, ⟨.polynomial 35, [64, 60, 23], ⟨346, true, (283027/1000000)⟩⟩, ⟨.polynomial 36, [61, 12, 52], ⟨368, true, (151881/500000)⟩⟩, ⟨.polynomial 37, [14, 15, 75, 55, 2], ⟨168, true, (80353/500000)⟩⟩, ⟨.polynomial 7, [15, 1, 32, 65, 4], ⟨36, true, (30963/200000)⟩⟩, ⟨.polynomial 10, [79, 36, 73, 61, 47], ⟨489, true, (109037/1000000)⟩⟩]
def state7 : List Endpoint := [⟨489, true, (109037/1000000)⟩, ⟨36, true, (30963/200000)⟩, ⟨168, true, (80353/500000)⟩, ⟨368, true, (151881/500000)⟩, ⟨346, true, (283027/1000000)⟩, ⟨17, false, (502693/1000000)⟩, ⟨168, false, (92603/250000)⟩, ⟨68, false, (499249/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 11, [78, 56, 75, 2, 7], ⟨178, true, (79607/500000)⟩⟩, ⟨.polynomial 13, [76, 27, 75, 57, 8], ⟨789, true, (171729/1000000)⟩⟩, ⟨.polynomial 14, [10, 2, 76, 63, 52], ⟨589, true, (14853/125000)⟩⟩, ⟨.polynomial 15, [73, 79, 70, 12, 7, 80, 54], ⟨146, true, (57013/500000)⟩⟩, ⟨.polynomial 38, [60, 14, 79, 71, 38, 70, 47], ⟨67, true, (96223/1000000)⟩⟩, ⟨.polynomial 39, [18, 62, 2, 22, 13, 7, 51], ⟨156, true, (56043/500000)⟩⟩, ⟨.polynomial 40, [23, 1, 64], ⟨17, true, (58499/200000)⟩⟩, ⟨.polynomial 25, [54, 82, 6], ⟨17, false, (20031/40000)⟩⟩]
def state8 : List Endpoint := [⟨17, false, (20031/40000)⟩, ⟨17, true, (58499/200000)⟩, ⟨156, true, (56043/500000)⟩, ⟨67, true, (96223/1000000)⟩, ⟨146, true, (57013/500000)⟩, ⟨589, true, (14853/125000)⟩, ⟨789, true, (171729/1000000)⟩, ⟨178, true, (79607/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 26, [3, 83, 64], ⟨68, true, (282223/1000000)⟩⟩, ⟨.polynomial 41, [75, 25, 8], ⟨138, true, (46247/125000)⟩⟩, ⟨.polynomial 42, [3, 65], ⟨127, true, (6743/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, true⟩, [64, 78, 28, 12, 65, 55], ⟨346, false, (183527/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, true⟩, [65, 79, 29, 13, 64, 55], ⟨368, false, (56591/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [62, 7, 30, 92, 94, 34, 27], ⟨467, true, (106063/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [6, 72, 9, 31, 23, 74, 34], ⟨469, true, (36589/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [7, 73, 10, 32, 23, 74, 34], ⟨569, true, (147633/1000000)⟩⟩]
def state9 : List Endpoint := [⟨569, true, (147633/1000000)⟩, ⟨469, true, (36589/250000)⟩, ⟨467, true, (106063/1000000)⟩, ⟨368, false, (56591/100000)⟩, ⟨346, false, (183527/250000)⟩, ⟨127, true, (6743/40000)⟩, ⟨138, true, (46247/125000)⟩, ⟨68, true, (282223/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨569, true, (147633/1000000)⟩, ⟨469, true, (36589/250000)⟩, ⟨467, true, (106063/1000000)⟩, ⟨368, false, (56591/100000)⟩, ⟨346, false, (183527/250000)⟩, ⟨127, true, (6743/40000)⟩, ⟨138, true, (46247/125000)⟩, ⟨68, true, (282223/1000000)⟩, ⟨17, false, (20031/40000)⟩, ⟨156, true, (56043/500000)⟩, ⟨67, true, (96223/1000000)⟩, ⟨146, true, (57013/500000)⟩, ⟨589, true, (14853/125000)⟩, ⟨789, true, (171729/1000000)⟩, ⟨178, true, (79607/500000)⟩, ⟨489, true, (109037/1000000)⟩, ⟨36, true, (30963/200000)⟩, ⟨59, true, (161373/500000)⟩, ⟨49, true, (321653/1000000)⟩, ⟨24, true, (302561/1000000)⟩, ⟨148, true, (25777/200000)⟩, ⟨58, true, (183357/500000)⟩, ⟨147, true, (164317/1000000)⟩, ⟨16, true, (12909/125000)⟩, ⟨456, true, (64371/500000)⟩, ⟨189, true, (122151/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 24, 25, 27, 28, 29, 30, 33, 46, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [8, 41, 10, 23, 59, 14], ⟨168, true, (80859/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [9, 42, 11, 24, 56, 26, 14], ⟨689, true, (119287/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [32, 1, 9, 25, 32], ⟨68, false, (487999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [0, 42, 59, 13, 67, 27, 48], ⟨457, true, (112707/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,9, false⟩, [1, 43, 60, 14, 22, 5, 19], ⟨479, true, (39167/250000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [2, 44, 61, 15, 22, 5, 17], ⟨579, true, (20397/125000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 45, 62, 16, 65, 5], ⟨178, true, (163077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [36, 5, 64, 14, 66, 65], ⟨16, true, (103581/1000000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (103581/1000000)⟩, ⟨178, true, (163077/1000000)⟩, ⟨579, true, (20397/125000)⟩, ⟨479, true, (39167/250000)⟩, ⟨457, true, (112707/1000000)⟩, ⟨68, false, (487999/1000000)⟩, ⟨689, true, (119287/500000)⟩, ⟨168, true, (80859/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [36, 30, 13, 61, 62, 58, 14], ⟨378, true, (30597/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [13, 11, 56, 60, 75, 28, 74], ⟨27, true, (29887/250000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,1, false⟩, [13, 49, 1, 57, 62, 21, 30], ⟨147, true, (41869/250000)⟩⟩, ⟨.polynomial 30, [1, 73, 64], ⟨24, true, (76387/250000)⟩⟩, ⟨.polynomial 31, [28, 4, 61], ⟨13, true, (87849/250000)⟩⟩, ⟨.polynomial 32, [76, 70, 14], ⟨49, true, (83089/250000)⟩⟩, ⟨.polynomial 0, [74, 6, 23], ⟨15, true, (308667/1000000)⟩⟩, ⟨.polynomial 33, [75, 72, 15], ⟨59, true, (333633/1000000)⟩⟩]
def state11 : List Endpoint := [⟨59, true, (333633/1000000)⟩, ⟨15, true, (308667/1000000)⟩, ⟨49, true, (83089/250000)⟩, ⟨13, true, (87849/250000)⟩, ⟨24, true, (76387/250000)⟩, ⟨147, true, (41869/250000)⟩, ⟨27, true, (29887/250000)⟩, ⟨378, true, (30597/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [46, 8, 15], ⟨68, false, (48769/100000)⟩⟩, ⟨.polynomial 1, [47, 9, 24], ⟨168, false, (73437/200000)⟩⟩, ⟨.polynomial 34, [48, 74, 11], ⟨17, false, (31057/62500)⟩⟩, ⟨.polynomial 35, [70, 66, 21], ⟨346, true, (292063/1000000)⟩⟩, ⟨.polynomial 36, [67, 11, 59], ⟨368, true, (77097/250000)⟩⟩, ⟨.polynomial 37, [13, 14, 80, 62, 2], ⟨168, true, (163879/1000000)⟩⟩, ⟨.polynomial 7, [14, 1, 29, 71, 4], ⟨36, true, (6339/40000)⟩⟩, ⟨.polynomial 10, [84, 35, 78, 68, 54], ⟨489, true, (111459/1000000)⟩⟩]
def state12 : List Endpoint := [⟨489, true, (111459/1000000)⟩, ⟨36, true, (6339/40000)⟩, ⟨168, true, (163879/1000000)⟩, ⟨368, true, (77097/250000)⟩, ⟨346, true, (292063/1000000)⟩, ⟨17, false, (31057/62500)⟩, ⟨168, false, (73437/200000)⟩, ⟨68, false, (48769/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 11, [83, 63, 80, 2, 7], ⟨178, true, (163593/1000000)⟩⟩, ⟨.polynomial 13, [81, 23, 80, 64, 8], ⟨789, true, (177837/1000000)⟩⟩, ⟨.polynomial 14, [10, 2, 81, 70, 59], ⟨589, true, (121201/1000000)⟩⟩, ⟨.polynomial 15, [79, 84, 76, 13, 7, 85, 61], ⟨146, true, (58107/500000)⟩⟩, ⟨.polynomial 38, [67, 15, 84, 77, 35, 76, 54], ⟨67, true, (19587/200000)⟩⟩, ⟨.polynomial 43, [90, 71, 5, 14, 84, 75, 62], ⟨158, true, (21753/125000)⟩⟩, ⟨.polynomial 39, [51, 70, 3, 22, 14, 8, 59], ⟨156, true, (28903/250000)⟩⟩, ⟨.polynomial 40, [23, 2, 72], ⟨17, true, (73629/250000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (73629/250000)⟩, ⟨156, true, (28903/250000)⟩, ⟨158, true, (21753/125000)⟩, ⟨67, true, (19587/200000)⟩, ⟨146, true, (58107/500000)⟩, ⟨589, true, (121201/1000000)⟩, ⟨789, true, (177837/1000000)⟩, ⟨178, true, (163593/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨17, true, (73629/250000)⟩, ⟨156, true, (28903/250000)⟩, ⟨158, true, (21753/125000)⟩, ⟨67, true, (19587/200000)⟩, ⟨146, true, (58107/500000)⟩, ⟨589, true, (121201/1000000)⟩, ⟨789, true, (177837/1000000)⟩, ⟨178, true, (163593/1000000)⟩, ⟨489, true, (111459/1000000)⟩, ⟨36, true, (6339/40000)⟩, ⟨59, true, (333633/1000000)⟩, ⟨49, true, (83089/250000)⟩, ⟨24, true, (76387/250000)⟩, ⟨147, true, (41869/250000)⟩, ⟨378, true, (30597/250000)⟩, ⟨16, true, (103581/1000000)⟩, ⟨579, true, (20397/125000)⟩, ⟨479, true, (39167/250000)⟩, ⟨457, true, (112707/1000000)⟩, ⟨148, true, (25777/200000)⟩, ⟨58, true, (183357/500000)⟩, ⟨456, true, (64371/500000)⟩, ⟨189, true, (122151/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 18, 20, 21, 23, 24, 26, 27, 28, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [27, 53, 7], ⟨17, false, (124099/250000)⟩⟩, ⟨.polynomial 26, [4, 54, 37], ⟨68, true, (56787/200000)⟩⟩, ⟨.polynomial 41, [47, 16, 9], ⟨138, true, (378981/1000000)⟩⟩, ⟨.polynomial 42, [3, 38], ⟨127, true, (8487/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, true⟩, [37, 50, 19, 13, 38, 28], ⟨346, false, (366849/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, true⟩, [38, 51, 20, 14, 37, 28], ⟨368, false, (565587/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [35, 7, 21, 63, 65, 24, 19], ⟨467, true, (106587/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [6, 45, 10, 22, 18, 47, 24], ⟨469, true, (18891/125000)⟩⟩]
def state14 : List Endpoint := [⟨469, true, (18891/125000)⟩, ⟨467, true, (106587/1000000)⟩, ⟨368, false, (565587/1000000)⟩, ⟨346, false, (366849/500000)⟩, ⟨127, true, (8487/50000)⟩, ⟨138, true, (378981/1000000)⟩, ⟨68, true, (56787/200000)⟩, ⟨17, false, (124099/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [7, 46, 11, 23, 18, 47, 24], ⟨569, true, (76363/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [8, 47, 12, 24, 65, 16], ⟨168, true, (164157/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [9, 48, 13, 25, 62, 32, 16], ⟨689, true, (120453/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [38, 1, 9, 26, 38], ⟨68, false, (485251/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [0, 48, 65, 15, 73, 33, 54], ⟨457, true, (112819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,9, false⟩, [1, 49, 66, 16, 24, 5, 21], ⟨479, true, (161397/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [2, 50, 67, 17, 24, 5, 19], ⟨579, true, (41989/250000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 51, 68, 18, 71, 5], ⟨178, true, (41117/250000)⟩⟩]
def state15 : List Endpoint := [⟨178, true, (41117/250000)⟩, ⟨579, true, (41989/250000)⟩, ⟨479, true, (161397/1000000)⟩, ⟨457, true, (112819/1000000)⟩, ⟨68, false, (485251/1000000)⟩, ⟨689, true, (120453/500000)⟩, ⟨168, true, (164157/1000000)⟩, ⟨569, true, (76363/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [42, 5, 70, 14, 72, 71], ⟨16, true, (103763/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [42, 30, 13, 67, 68, 64, 14], ⟨378, true, (123343/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [13, 11, 62, 66, 81, 30, 80], ⟨27, true, (119941/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,1, false⟩, [13, 55, 1, 63, 68, 23, 38], ⟨147, true, (6759/40000)⟩⟩, ⟨.polynomial 30, [1, 79, 70], ⟨24, true, (305941/1000000)⟩⟩, ⟨.polynomial 32, [81, 75, 13], ⟨49, true, (42141/125000)⟩⟩, ⟨.polynomial 0, [79, 5, 23], ⟨15, true, (2499/8000)⟩⟩, ⟨.polynomial 33, [80, 77, 14], ⟨59, true, (169363/500000)⟩⟩]
def state16 : List Endpoint := [⟨59, true, (169363/500000)⟩, ⟨15, true, (2499/8000)⟩, ⟨49, true, (42141/125000)⟩, ⟨24, true, (305941/1000000)⟩, ⟨147, true, (6759/40000)⟩, ⟨27, true, (119941/1000000)⟩, ⟨378, true, (123343/1000000)⟩, ⟨16, true, (103763/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 1, [51, 7, 14], ⟨68, false, (485069/1000000)⟩⟩, ⟨.polynomial 1, [52, 8, 23], ⟨168, false, (365291/1000000)⟩⟩, ⟨.polynomial 34, [53, 79, 10], ⟨17, false, (495521/1000000)⟩⟩, ⟨.polynomial 35, [75, 71, 20], ⟨346, true, (292587/1000000)⟩⟩, ⟨.polynomial 36, [72, 10, 64], ⟨368, true, (309343/1000000)⟩⟩, ⟨.polynomial 5, [85, 68, 84, 31, 58], ⟨189, true, (61157/500000)⟩⟩, ⟨.polynomial 37, [13, 14, 86, 68, 3], ⟨168, true, (16469/100000)⟩⟩, ⟨.polynomial 7, [14, 2, 29, 77, 5], ⟨36, true, (80079/500000)⟩⟩]
def state17 : List Endpoint := [⟨36, true, (80079/500000)⟩, ⟨168, true, (16469/100000)⟩, ⟨189, true, (61157/500000)⟩, ⟨368, true, (309343/1000000)⟩, ⟨346, true, (292587/1000000)⟩, ⟨17, false, (495521/1000000)⟩, ⟨168, false, (365291/1000000)⟩, ⟨68, false, (485069/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨36, true, (80079/500000)⟩, ⟨168, true, (16469/100000)⟩, ⟨189, true, (61157/500000)⟩, ⟨346, true, (292587/1000000)⟩, ⟨168, false, (365291/1000000)⟩, ⟨68, false, (485069/1000000)⟩, ⟨59, true, (169363/500000)⟩, ⟨15, true, (2499/8000)⟩, ⟨49, true, (42141/125000)⟩, ⟨24, true, (305941/1000000)⟩, ⟨147, true, (6759/40000)⟩, ⟨378, true, (123343/1000000)⟩, ⟨16, true, (103763/1000000)⟩, ⟨579, true, (41989/250000)⟩, ⟨479, true, (161397/1000000)⟩, ⟨457, true, (112819/1000000)⟩, ⟨689, true, (120453/500000)⟩, ⟨68, true, (56787/200000)⟩, ⟨158, true, (21753/125000)⟩, ⟨589, true, (121201/1000000)⟩, ⟨58, true, (183357/500000)⟩, ⟨456, true, (64371/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 21, 30, 34, 37, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 8, [12, 35, 17, 37, 4], ⟨67, true, (6169/62500)⟩⟩, ⟨.polynomial 9, [58, 19, 56, 42, 28], ⟨148, true, (12903/100000)⟩⟩, ⟨.polynomial 10, [59, 21, 53, 43, 29], ⟨489, true, (14027/125000)⟩⟩, ⟨.polynomial 11, [58, 38, 55, 4, 8], ⟨178, true, (20579/125000)⟩⟩, ⟨.polynomial 13, [56, 20, 55, 39, 9], ⟨789, true, (35849/200000)⟩⟩, ⟨.polynomial 14, [11, 2, 56, 45, 34], ⟨589, true, (122183/1000000)⟩⟩, ⟨.polynomial 15, [54, 59, 51, 14, 9, 60, 36], ⟨146, true, (73/625)⟩⟩, ⟨.polynomial 43, [64, 45, 4, 14, 58, 49, 36], ⟨158, true, (87399/500000)⟩⟩]
def state18 : List Endpoint := [⟨158, true, (87399/500000)⟩, ⟨146, true, (73/625)⟩, ⟨589, true, (122183/1000000)⟩, ⟨789, true, (35849/200000)⟩, ⟨178, true, (20579/125000)⟩, ⟨489, true, (14027/125000)⟩, ⟨148, true, (12903/100000)⟩, ⟨67, true, (6169/62500)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 39, [28, 44, 2, 20, 14, 9, 33], ⟨156, true, (117019/1000000)⟩⟩, ⟨.polynomial 40, [21, 8, 46], ⟨17, true, (295467/1000000)⟩⟩, ⟨.polynomial 25, [36, 62, 6], ⟨17, false, (495357/1000000)⟩⟩, ⟨.polynomial 26, [10, 63, 46], ⟨68, true, (8897/31250)⟩⟩, ⟨.polynomial 41, [56, 23, 8], ⟨138, true, (15239/40000)⟩⟩, ⟨.polynomial 42, [3, 47], ⟨127, true, (10643/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, true⟩, [46, 59, 26, 14, 47, 37], ⟨346, false, (45841/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, true⟩, [47, 60, 27, 15, 46, 37], ⟨368, false, (141349/250000)⟩⟩]
def state19 : List Endpoint := [⟨368, false, (141349/250000)⟩, ⟨346, false, (45841/62500)⟩, ⟨127, true, (10643/62500)⟩, ⟨138, true, (15239/40000)⟩, ⟨68, true, (8897/31250)⟩, ⟨17, false, (495357/1000000)⟩, ⟨17, true, (295467/1000000)⟩, ⟨156, true, (117019/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [44, 7, 28, 72, 74, 31, 26], ⟨467, true, (106821/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [6, 54, 16, 29, 25, 56, 31], ⟨469, true, (3829/25000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [7, 55, 17, 30, 24, 56, 31], ⟨569, true, (77417/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [8, 56, 18, 31, 74, 15], ⟨168, true, (164779/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [9, 57, 19, 32, 71, 22, 15], ⟨689, true, (241569/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [47, 1, 9, 33, 47], ⟨68, false, (484447/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [0, 57, 74, 21, 82, 43, 63], ⟨457, true, (28213/250000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,9, false⟩, [1, 58, 75, 22, 31, 5, 20], ⟨479, true, (40813/250000)⟩⟩]
def state20 : List Endpoint := [⟨479, true, (40813/250000)⟩, ⟨457, true, (28213/250000)⟩, ⟨68, false, (484447/1000000)⟩, ⟨689, true, (241569/1000000)⟩, ⟨168, true, (164779/1000000)⟩, ⟨569, true, (77417/500000)⟩, ⟨469, true, (3829/25000)⟩, ⟨467, true, (106821/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [2, 59, 76, 23, 30, 5, 18], ⟨579, true, (170021/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 60, 77, 24, 80, 5], ⟨178, true, (164861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [51, 5, 79, 14, 81, 80], ⟨16, true, (25961/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [51, 37, 13, 76, 77, 73, 14], ⟨378, true, (24711/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [13, 11, 71, 75, 90, 37, 89], ⟨27, true, (3/25)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,1, false⟩, [13, 64, 1, 72, 77, 22, 27], ⟨147, true, (16941/100000)⟩⟩, ⟨.polynomial 30, [1, 88, 79], ⟨24, true, (153/500)⟩⟩, ⟨.polynomial 32, [90, 84, 13], ⟨49, true, (8479/25000)⟩⟩]
def state21 : List Endpoint := [⟨49, true, (8479/25000)⟩, ⟨24, true, (153/500)⟩, ⟨147, true, (16941/100000)⟩, ⟨27, true, (3/25)⟩, ⟨378, true, (24711/200000)⟩, ⟨16, true, (25961/250000)⟩, ⟨178, true, (164861/1000000)⟩, ⟨579, true, (170021/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨49, true, (8479/25000)⟩, ⟨24, true, (153/500)⟩, ⟨147, true, (16941/100000)⟩, ⟨378, true, (24711/200000)⟩, ⟨16, true, (25961/250000)⟩, ⟨178, true, (164861/1000000)⟩, ⟨579, true, (170021/1000000)⟩, ⟨479, true, (40813/250000)⟩, ⟨457, true, (28213/250000)⟩, ⟨689, true, (241569/1000000)⟩, ⟨168, true, (164779/1000000)⟩, ⟨569, true, (77417/500000)⟩, ⟨467, true, (106821/1000000)⟩, ⟨68, true, (8897/31250)⟩, ⟨156, true, (117019/1000000)⟩, ⟨158, true, (87399/500000)⟩, ⟨589, true, (122183/1000000)⟩, ⟨58, true, (183357/500000)⟩, ⟨456, true, (64371/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 20, 23, 24, 26, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 0, [53, 4, 14], ⟨15, true, (313863/1000000)⟩⟩, ⟨.polynomial 33, [54, 51, 12], ⟨59, true, (170417/500000)⟩⟩, ⟨.polynomial 1, [25, 6, 12], ⟨68, false, (242183/500000)⟩⟩, ⟨.polynomial 1, [26, 7, 16], ⟨168, false, (364441/1000000)⟩⟩, ⟨.polynomial 34, [27, 53, 9], ⟨17, false, (61891/125000)⟩⟩, ⟨.polynomial 35, [49, 45, 17], ⟨346, true, (292821/1000000)⟩⟩, ⟨.polynomial 36, [46, 9, 38], ⟨368, true, (61911/200000)⟩⟩, ⟨.polynomial 5, [59, 42, 58, 22, 32], ⟨189, true, (122423/1000000)⟩⟩]
def state22 : List Endpoint := [⟨189, true, (122423/1000000)⟩, ⟨368, true, (61911/200000)⟩, ⟨346, true, (292821/1000000)⟩, ⟨17, false, (61891/125000)⟩, ⟨168, false, (364441/1000000)⟩, ⟨68, false, (242183/500000)⟩, ⟨59, true, (170417/500000)⟩, ⟨15, true, (313863/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 37, [12, 13, 60, 42, 3], ⟨168, true, (16493/100000)⟩⟩, ⟨.polynomial 7, [13, 2, 22, 51, 5], ⟨36, true, (160857/1000000)⟩⟩, ⟨.polynomial 8, [14, 42, 23, 44, 6], ⟨67, true, (99151/1000000)⟩⟩, ⟨.polynomial 9, [65, 26, 63, 49, 35], ⟨148, true, (129277/1000000)⟩⟩, ⟨.polynomial 10, [66, 28, 60, 50, 36], ⟨489, true, (112529/1000000)⟩⟩, ⟨.polynomial 11, [65, 45, 62, 4, 10], ⟨178, true, (164917/1000000)⟩⟩, ⟨.polynomial 13, [63, 23, 62, 46, 11], ⟨789, true, (11227/62500)⟩⟩, ⟨.polynomial 14, [13, 2, 63, 52, 41], ⟨589, true, (3831/31250)⟩⟩]
def state23 : List Endpoint := [⟨589, true, (3831/31250)⟩, ⟨789, true, (11227/62500)⟩, ⟨178, true, (164917/1000000)⟩, ⟨489, true, (112529/1000000)⟩, ⟨148, true, (129277/1000000)⟩, ⟨67, true, (99151/1000000)⟩, ⟨36, true, (160857/1000000)⟩, ⟨168, true, (16493/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 15, [61, 66, 58, 16, 10, 67, 43], ⟨146, true, (117051/1000000)⟩⟩, ⟨.polynomial 43, [71, 52, 4, 16, 65, 56, 43], ⟨158, true, (87557/500000)⟩⟩, ⟨.polynomial 39, [35, 51, 2, 22, 16, 9, 40], ⟨156, true, (117569/1000000)⟩⟩, ⟨.polynomial 40, [23, 8, 53], ⟨17, true, (59199/200000)⟩⟩, ⟨.polynomial 25, [43, 69, 6], ⟨17, false, (15471/31250)⟩⟩, ⟨.polynomial 26, [10, 70, 53], ⟨68, true, (285151/1000000)⟩⟩, ⟨.polynomial 41, [63, 25, 8], ⟨138, true, (11921/31250)⟩⟩, ⟨.polynomial 42, [3, 54], ⟨127, true, (170593/1000000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (170593/1000000)⟩, ⟨138, true, (11921/31250)⟩, ⟨68, true, (285151/1000000)⟩, ⟨17, false, (15471/31250)⟩, ⟨17, true, (59199/200000)⟩, ⟨156, true, (117569/1000000)⟩, ⟨158, true, (87557/500000)⟩, ⟨146, true, (117051/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, true⟩, [53, 66, 28, 14, 54, 44], ⟨346, false, (183337/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, true⟩, [54, 67, 29, 15, 53, 44], ⟨368, false, (8833/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [51, 7, 30, 79, 81, 34, 28], ⟨467, true, (10689/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [6, 61, 16, 31, 27, 63, 34], ⟨469, true, (153977/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [7, 62, 17, 32, 26, 63, 34], ⟨569, true, (155711/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [8, 63, 18, 33, 81, 15], ⟨168, true, (164961/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [9, 64, 19, 34, 78, 22, 15], ⟨689, true, (120897/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [54, 1, 9, 35, 54], ⟨68, false, (60523/125000)⟩⟩]
def state25 : List Endpoint := [⟨68, false, (60523/125000)⟩, ⟨689, true, (120897/500000)⟩, ⟨168, true, (164961/1000000)⟩, ⟨569, true, (155711/1000000)⟩, ⟨469, true, (153977/1000000)⟩, ⟨467, true, (10689/100000)⟩, ⟨368, false, (8833/15625)⟩, ⟨346, false, (183337/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [0, 64, 81, 21, 89, 50, 70], ⟨457, true, (112863/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,9, false⟩, [1, 65, 82, 22, 33, 5, 20], ⟨479, true, (8201/50000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [2, 66, 83, 23, 32, 5, 18], ⟨579, true, (21359/125000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 67, 84, 24, 87, 5], ⟨178, true, (32997/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [58, 5, 86, 14, 88, 87], ⟨16, true, (25973/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 39, 13, 83, 84, 80, 14], ⟨378, true, (15451/125000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [13, 11, 78, 82, 97, 39, 96], ⟨27, true, (120011/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,1, false⟩, [13, 71, 1, 79, 84, 22, 27], ⟨147, true, (169627/1000000)⟩⟩]
def state26 : List Endpoint := [⟨147, true, (169627/1000000)⟩, ⟨27, true, (120011/1000000)⟩, ⟨378, true, (15451/125000)⟩, ⟨16, true, (25973/250000)⟩, ⟨178, true, (32997/200000)⟩, ⟨579, true, (21359/125000)⟩, ⟨479, true, (8201/50000)⟩, ⟨457, true, (112863/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨147, true, (169627/1000000)⟩, ⟨27, true, (120011/1000000)⟩, ⟨378, true, (15451/125000)⟩, ⟨16, true, (25973/250000)⟩, ⟨178, true, (32997/200000)⟩, ⟨579, true, (21359/125000)⟩, ⟨479, true, (8201/50000)⟩, ⟨457, true, (112863/1000000)⟩, ⟨689, true, (120897/500000)⟩, ⟨168, true, (164961/1000000)⟩, ⟨569, true, (155711/1000000)⟩, ⟨469, true, (153977/1000000)⟩, ⟨467, true, (10689/100000)⟩, ⟨68, true, (285151/1000000)⟩, ⟨156, true, (117569/1000000)⟩, ⟨158, true, (87557/500000)⟩, ⟨589, true, (3831/31250)⟩, ⟨58, true, (183357/500000)⟩, ⟨456, true, (64371/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 18, 21, 22, 24, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 30, [1, 55, 46], ⟨24, true, (306011/1000000)⟩⟩, ⟨.polynomial 32, [57, 51, 12], ⟨49, true, (339977/1000000)⟩⟩, ⟨.polynomial 0, [55, 5, 16], ⟨15, true, (314461/1000000)⟩⟩, ⟨.polynomial 33, [56, 53, 13], ⟨59, true, (341711/1000000)⟩⟩, ⟨.polynomial 1, [27, 7, 13], ⟨68, false, (60517/125000)⟩⟩, ⟨.polynomial 1, [28, 8, 18], ⟨168, false, (181973/500000)⟩⟩, ⟨.polynomial 34, [29, 55, 10], ⟨17, false, (123751/250000)⟩⟩, ⟨.polynomial 35, [51, 47, 19], ⟨346, true, (29289/100000)⟩⟩]
def state27 : List Endpoint := [⟨346, true, (29289/100000)⟩, ⟨17, false, (123751/250000)⟩, ⟨168, false, (181973/500000)⟩, ⟨68, false, (60517/125000)⟩, ⟨59, true, (341711/1000000)⟩, ⟨15, true, (314461/1000000)⟩, ⟨49, true, (339977/1000000)⟩, ⟨24, true, (306011/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 36, [48, 10, 40], ⟨368, true, (38701/125000)⟩⟩, ⟨.polynomial 5, [61, 44, 60, 24, 34], ⟨189, true, (30617/250000)⟩⟩, ⟨.polynomial 37, [13, 14, 62, 44, 3], ⟨168, true, (82507/500000)⟩⟩, ⟨.polynomial 7, [14, 2, 24, 53, 5], ⟨36, true, (80623/500000)⟩⟩, ⟨.polynomial 8, [15, 44, 25, 46, 6], ⟨67, true, (99413/1000000)⟩⟩, ⟨.polynomial 9, [67, 28, 65, 51, 37], ⟨148, true, (129377/1000000)⟩⟩, ⟨.polynomial 10, [68, 30, 62, 52, 38], ⟨489, true, (112659/1000000)⟩⟩, ⟨.polynomial 11, [67, 47, 64, 4, 10], ⟨178, true, (41253/250000)⟩⟩]
def state28 : List Endpoint := [⟨178, true, (41253/250000)⟩, ⟨489, true, (112659/1000000)⟩, ⟨148, true, (129377/1000000)⟩, ⟨67, true, (99413/1000000)⟩, ⟨36, true, (80623/500000)⟩, ⟨168, true, (82507/500000)⟩, ⟨189, true, (30617/250000)⟩, ⟨368, true, (38701/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 13, [65, 24, 64, 48, 11], ⟨789, true, (179761/1000000)⟩⟩, ⟨.polynomial 14, [13, 2, 65, 54, 43], ⟨589, true, (122763/1000000)⟩⟩, ⟨.polynomial 15, [63, 68, 60, 16, 10, 69, 45], ⟨146, true, (2343/20000)⟩⟩, ⟨.polynomial 43, [73, 54, 4, 16, 67, 58, 45], ⟨158, true, (175243/1000000)⟩⟩, ⟨.polynomial 39, [37, 53, 2, 23, 16, 9, 42], ⟨156, true, (117793/1000000)⟩⟩, ⟨.polynomial 40, [24, 8, 55], ⟨17, true, (59261/200000)⟩⟩, ⟨.polynomial 25, [45, 71, 6], ⟨17, false, (494977/1000000)⟩⟩, ⟨.polynomial 26, [10, 72, 55], ⟨68, true, (285413/1000000)⟩⟩]
def state29 : List Endpoint := [⟨68, true, (285413/1000000)⟩, ⟨17, false, (494977/1000000)⟩, ⟨17, true, (59261/200000)⟩, ⟨156, true, (117793/1000000)⟩, ⟨158, true, (175243/1000000)⟩, ⟨146, true, (2343/20000)⟩, ⟨589, true, (122763/1000000)⟩, ⟨789, true, (179761/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 41, [65, 26, 8], ⟨138, true, (19081/50000)⟩⟩, ⟨.polynomial 42, [3, 56], ⟨127, true, (170771/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, true⟩, [55, 68, 29, 14, 56, 46], ⟨346, false, (146657/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, true⟩, [56, 69, 30, 15, 55, 46], ⟨368, false, (282631/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [53, 7, 31, 81, 83, 35, 28], ⟨467, true, (26731/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [6, 63, 16, 32, 27, 65, 35], ⟨469, true, (15431/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [7, 64, 17, 33, 26, 65, 35], ⟨569, true, (78037/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [8, 65, 18, 34, 83, 15], ⟨168, true, (41257/250000)⟩⟩]
def state30 : List Endpoint := [⟨168, true, (41257/250000)⟩, ⟨569, true, (78037/500000)⟩, ⟨469, true, (15431/100000)⟩, ⟨467, true, (26731/250000)⟩, ⟨368, false, (282631/500000)⟩, ⟨346, false, (146657/200000)⟩, ⟨127, true, (170771/1000000)⟩, ⟨138, true, (19081/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [9, 66, 19, 35, 80, 22, 15], ⟨689, true, (241877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [56, 1, 9, 36, 56], ⟨68, false, (484069/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [0, 66, 83, 21, 91, 52, 72], ⟨457, true, (112867/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,9, false⟩, [1, 67, 84, 22, 33, 5, 20], ⟨479, true, (164333/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [2, 68, 85, 23, 32, 5, 18], ⟨579, true, (171227/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 69, 86, 24, 89, 5], ⟨178, true, (165037/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [60, 5, 88, 14, 90, 89], ⟨16, true, (1299/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 39, 13, 85, 86, 82, 14], ⟨378, true, (123623/1000000)⟩⟩]
def state31 : List Endpoint := [⟨378, true, (123623/1000000)⟩, ⟨16, true, (1299/12500)⟩, ⟨178, true, (165037/1000000)⟩, ⟨579, true, (171227/1000000)⟩, ⟨479, true, (164333/1000000)⟩, ⟨457, true, (112867/1000000)⟩, ⟨68, false, (484069/1000000)⟩, ⟨689, true, (241877/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨378, true, (123623/1000000)⟩, ⟨16, true, (1299/12500)⟩, ⟨178, true, (165037/1000000)⟩, ⟨579, true, (171227/1000000)⟩, ⟨479, true, (164333/1000000)⟩, ⟨457, true, (112867/1000000)⟩, ⟨689, true, (241877/1000000)⟩, ⟨168, true, (41257/250000)⟩, ⟨569, true, (78037/500000)⟩, ⟨469, true, (15431/100000)⟩, ⟨467, true, (26731/250000)⟩, ⟨368, false, (282631/500000)⟩, ⟨346, false, (146657/200000)⟩, ⟨68, true, (285413/1000000)⟩, ⟨156, true, (117793/1000000)⟩, ⟨158, true, (175243/1000000)⟩, ⟨146, true, (2343/20000)⟩, ⟨589, true, (122763/1000000)⟩, ⟨148, true, (129377/1000000)⟩, ⟨24, true, (306011/1000000)⟩, ⟨58, true, (183357/500000)⟩, ⟨456, true, (64371/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 19, 20, 21, 22, 26, 39, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [12, 10, 43, 47, 62, 19, 61], ⟨27, true, (24003/200000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,1, false⟩, [12, 36, 1, 44, 49, 17, 19], ⟨147, true, (33943/200000)⟩⟩, ⟨.polynomial 30, [1, 60, 51], ⟨24, true, (61203/200000)⟩⟩, ⟨.polynomial 32, [62, 56, 12], ⟨49, true, (34031/100000)⟩⟩, ⟨.polynomial 0, [60, 5, 18], ⟨15, true, (314713/1000000)⟩⟩, ⟨.polynomial 33, [61, 58, 13], ⟨59, true, (171037/500000)⟩⟩, ⟨.polynomial 1, [32, 7, 13], ⟨68, false, (484041/1000000)⟩⟩, ⟨.polynomial 1, [33, 8, 20], ⟨168, false, (45457/125000)⟩⟩]
def state32 : List Endpoint := [⟨168, false, (45457/125000)⟩, ⟨68, false, (484041/1000000)⟩, ⟨59, true, (171037/500000)⟩, ⟨15, true, (314713/1000000)⟩, ⟨49, true, (34031/100000)⟩, ⟨24, true, (61203/200000)⟩, ⟨147, true, (33943/200000)⟩, ⟨27, true, (24003/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 34, [34, 60, 10], ⟨17, false, (61869/125000)⟩⟩, ⟨.polynomial 35, [56, 52, 19], ⟨346, true, (73231/250000)⟩⟩, ⟨.polynomial 36, [53, 10, 45], ⟨368, true, (309623/1000000)⟩⟩, ⟨.polynomial 5, [66, 49, 65, 26, 39], ⟨189, true, (61243/500000)⟩⟩, ⟨.polynomial 37, [13, 14, 67, 49, 3], ⟨168, true, (165051/1000000)⟩⟩, ⟨.polynomial 7, [14, 2, 26, 58, 5], ⟨36, true, (161469/1000000)⟩⟩, ⟨.polynomial 8, [15, 49, 27, 51, 6], ⟨67, true, (49783/500000)⟩⟩, ⟨.polynomial 9, [72, 30, 70, 56, 42], ⟨148, true, (64709/500000)⟩⟩]
def state33 : List Endpoint := [⟨148, true, (64709/500000)⟩, ⟨67, true, (49783/500000)⟩, ⟨36, true, (161469/1000000)⟩, ⟨168, true, (165051/1000000)⟩, ⟨189, true, (61243/500000)⟩, ⟨368, true, (309623/1000000)⟩, ⟨346, true, (73231/250000)⟩, ⟨17, false, (61869/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 10, [73, 33, 67, 57, 43], ⟨489, true, (112713/1000000)⟩⟩, ⟨.polynomial 11, [72, 52, 69, 4, 10], ⟨178, true, (165051/1000000)⟩⟩, ⟨.polynomial 13, [70, 24, 69, 53, 11], ⟨789, true, (44953/250000)⟩⟩, ⟨.polynomial 14, [13, 2, 70, 59, 48], ⟨589, true, (122833/1000000)⟩⟩, ⟨.polynomial 15, [68, 73, 65, 16, 10, 74, 50], ⟨146, true, (11719/100000)⟩⟩, ⟨.polynomial 43, [78, 59, 4, 16, 72, 63, 50], ⟨158, true, (175297/1000000)⟩⟩, ⟨.polynomial 39, [42, 58, 2, 23, 16, 9, 47], ⟨156, true, (1842/15625)⟩⟩, ⟨.polynomial 40, [24, 8, 60], ⟨17, true, (148243/500000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (148243/500000)⟩, ⟨156, true, (1842/15625)⟩, ⟨158, true, (175297/1000000)⟩, ⟨146, true, (11719/100000)⟩, ⟨589, true, (122833/1000000)⟩, ⟨789, true, (44953/250000)⟩, ⟨178, true, (165051/1000000)⟩, ⟨489, true, (112713/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 25, [50, 76, 6], ⟨17, false, (247469/500000)⟩⟩, ⟨.polynomial 26, [10, 77, 60], ⟨68, true, (142783/500000)⟩⟩, ⟨.polynomial 41, [70, 26, 8], ⟨138, true, (190837/500000)⟩⟩, ⟨.polynomial 42, [3, 61], ⟨127, true, (42719/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, true⟩, [60, 73, 29, 14, 61, 51], ⟨346, false, (733247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, true⟩, [61, 74, 30, 15, 60, 51], ⟨368, false, (35327/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [58, 7, 31, 86, 88, 35, 28], ⟨467, true, (53469/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,9, false⟩, [6, 68, 16, 32, 27, 70, 35], ⟨469, true, (154447/1000000)⟩⟩]
def state35 : List Endpoint := [⟨469, true, (154447/1000000)⟩, ⟨467, true, (53469/500000)⟩, ⟨368, false, (35327/62500)⟩, ⟨346, false, (733247/1000000)⟩, ⟨127, true, (42719/250000)⟩, ⟨138, true, (190837/500000)⟩, ⟨68, true, (142783/500000)⟩, ⟨17, false, (247469/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [7, 69, 17, 33, 26, 70, 35], ⟨569, true, (78113/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [8, 70, 18, 34, 88, 15], ⟨168, true, (165059/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [9, 71, 19, 35, 85, 22, 15], ⟨689, true, (241911/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [61, 1, 9, 36, 61], ⟨68, false, (48401/100000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [0, 71, 88, 21, 96, 57, 77], ⟨457, true, (11287/100000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [1, 72, 89, 22, 31, 4, 17], ⟨579, true, (1371/8000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [2, 73, 90, 23, 93, 4], ⟨178, true, (165063/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [64, 4, 92, 13, 94, 93], ⟨16, true, (1624/15625)⟩⟩]
def state36 : List Endpoint := [⟨16, true, (1624/15625)⟩, ⟨178, true, (165063/1000000)⟩, ⟨579, true, (1371/8000)⟩, ⟨457, true, (11287/100000)⟩, ⟨68, false, (48401/100000)⟩, ⟨689, true, (241911/1000000)⟩, ⟨168, true, (165059/1000000)⟩, ⟨569, true, (78113/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨16, true, (1624/15625)⟩, ⟨178, true, (165063/1000000)⟩, ⟨579, true, (1371/8000)⟩, ⟨457, true, (11287/100000)⟩, ⟨689, true, (241911/1000000)⟩, ⟨168, true, (165059/1000000)⟩, ⟨569, true, (78113/500000)⟩, ⟨469, true, (154447/1000000)⟩, ⟨467, true, (53469/500000)⟩, ⟨368, false, (35327/62500)⟩, ⟨346, false, (733247/1000000)⟩, ⟨127, true, (42719/250000)⟩, ⟨138, true, (190837/500000)⟩, ⟨68, true, (142783/500000)⟩, ⟨156, true, (1842/15625)⟩, ⟨158, true, (175297/1000000)⟩, ⟨146, true, (11719/100000)⟩, ⟨589, true, (122833/1000000)⟩, ⟨148, true, (64709/500000)⟩, ⟨24, true, (61203/200000)⟩, ⟨147, true, (33943/200000)⟩, ⟨58, true, (183357/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 24, 37, 38, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [24, 20, 11, 48, 49, 45, 12], ⟨378, true, (123629/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [11, 9, 43, 47, 61, 20, 60], ⟨27, true, (120017/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,1, false⟩, [11, 37, 1, 44, 49, 18, 20], ⟨147, true, (169751/1000000)⟩⟩, ⟨.polynomial 30, [1, 60, 51], ⟨24, true, (306017/1000000)⟩⟩, ⟨.polynomial 32, [62, 56, 11], ⟨49, true, (340447/1000000)⟩⟩, ⟨.polynomial 0, [60, 5, 19], ⟨15, true, (39353/125000)⟩⟩, ⟨.polynomial 33, [61, 58, 12], ⟨59, true, (171113/500000)⟩⟩, ⟨.polynomial 1, [33, 7, 12], ⟨68, false, (241997/500000)⟩⟩]
def state37 : List Endpoint := [⟨68, false, (241997/500000)⟩, ⟨59, true, (171113/500000)⟩, ⟨15, true, (39353/125000)⟩, ⟨49, true, (340447/1000000)⟩, ⟨24, true, (306017/1000000)⟩, ⟨147, true, (169751/1000000)⟩, ⟨27, true, (120017/1000000)⟩, ⟨378, true, (123629/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 1, [34, 8, 21], ⟨168, false, (363487/1000000)⟩⟩, ⟨.polynomial 34, [35, 60, 10], ⟨17, false, (247463/500000)⟩⟩, ⟨.polynomial 35, [56, 52, 18], ⟨346, true, (146469/500000)⟩⟩, ⟨.polynomial 36, [53, 10, 46], ⟨368, true, (309629/1000000)⟩⟩, ⟨.polynomial 5, [66, 50, 65, 27, 40], ⟨189, true, (122493/1000000)⟩⟩, ⟨.polynomial 37, [13, 14, 67, 50, 3], ⟨168, true, (165071/1000000)⟩⟩, ⟨.polynomial 7, [14, 2, 27, 58, 5], ⟨36, true, (161599/1000000)⟩⟩, ⟨.polynomial 8, [15, 50, 28, 52, 6], ⟨67, true, (12457/125000)⟩⟩]
def state38 : List Endpoint := [⟨67, true, (12457/125000)⟩, ⟨36, true, (161599/1000000)⟩, ⟨168, true, (165071/1000000)⟩, ⟨189, true, (122493/1000000)⟩, ⟨368, true, (309629/1000000)⟩, ⟨346, true, (146469/500000)⟩, ⟨17, false, (247463/500000)⟩, ⟨168, false, (363487/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 9, [72, 31, 70, 56, 43], ⟨148, true, (25887/200000)⟩⟩, ⟨.polynomial 10, [73, 34, 67, 57, 44], ⟨489, true, (22547/200000)⟩⟩, ⟨.polynomial 11, [72, 53, 69, 4, 10], ⟨178, true, (165071/1000000)⟩⟩, ⟨.polynomial 13, [70, 23, 69, 54, 11], ⟨789, true, (44959/250000)⟩⟩, ⟨.polynomial 14, [13, 2, 70, 59, 49], ⟨589, true, (122863/1000000)⟩⟩, ⟨.polynomial 15, [68, 73, 65, 16, 10, 74, 51], ⟨146, true, (117207/1000000)⟩⟩, ⟨.polynomial 43, [78, 60, 4, 16, 72, 63, 51], ⟨158, true, (4383/25000)⟩⟩, ⟨.polynomial 39, [44, 59, 2, 23, 16, 9, 48], ⟨156, true, (117931/1000000)⟩⟩]
def state39 : List Endpoint := [⟨156, true, (117931/1000000)⟩, ⟨158, true, (4383/25000)⟩, ⟨146, true, (117207/1000000)⟩, ⟨589, true, (122863/1000000)⟩, ⟨789, true, (44959/250000)⟩, ⟨178, true, (165071/1000000)⟩, ⟨489, true, (22547/200000)⟩, ⟨148, true, (25887/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨156, true, (117931/1000000)⟩, ⟨158, true, (4383/25000)⟩, ⟨146, true, (117207/1000000)⟩, ⟨589, true, (122863/1000000)⟩, ⟨789, true, (44959/250000)⟩, ⟨178, true, (165071/1000000)⟩, ⟨148, true, (25887/200000)⟩, ⟨67, true, (12457/125000)⟩, ⟨36, true, (161599/1000000)⟩, ⟨189, true, (122493/1000000)⟩, ⟨59, true, (171113/500000)⟩, ⟨24, true, (306017/1000000)⟩, ⟨147, true, (169751/1000000)⟩, ⟨378, true, (123629/1000000)⟩, ⟨16, true, (1624/15625)⟩, ⟨579, true, (1371/8000)⟩, ⟨457, true, (11287/100000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 17, 20, 21, 23, 24, 26, 27, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 40, [14, 7, 30], ⟨17, true, (18537/62500)⟩⟩, ⟨.polynomial 25, [22, 45, 6], ⟨17, false, (247459/500000)⟩⟩, ⟨.polynomial 26, [9, 46, 31], ⟨68, true, (35707/125000)⟩⟩, ⟨.polynomial 41, [39, 16, 8], ⟨138, true, (3817/10000)⟩⟩, ⟨.polynomial 42, [3, 32], ⟨127, true, (170937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, true⟩, [31, 42, 19, 13, 32, 23], ⟨346, false, (366613/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, true⟩, [32, 43, 20, 14, 31, 23], ⟨368, false, (17663/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [30, 7, 21, 55, 57, 23, 19], ⟨467, true, (1671/15625)⟩⟩]
def state40 : List Endpoint := [⟨467, true, (1671/15625)⟩, ⟨368, false, (17663/31250)⟩, ⟨346, false, (366613/500000)⟩, ⟨127, true, (170937/1000000)⟩, ⟨138, true, (3817/10000)⟩, ⟨68, true, (35707/125000)⟩, ⟨17, false, (247459/500000)⟩, ⟨17, true, (18537/62500)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [6, 38, 15, 22, 18, 39, 23], ⟨569, true, (156291/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [7, 39, 16, 23, 56, 14], ⟨168, true, (6603/40000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [8, 40, 17, 24, 53, 19, 14], ⟨689, true, (241927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [32, 1, 8, 25, 32], ⟨68, false, (241989/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [0, 41, 56, 19, 22, 3, 15], ⟨579, true, (85719/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [1, 42, 57, 20, 60, 3], ⟨178, true, (165077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [34, 3, 59, 11, 61, 60], ⟨16, true, (20789/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [34, 27, 10, 56, 57, 53, 11], ⟨378, true, (7727/62500)⟩⟩]
def state41 : List Endpoint := [⟨378, true, (7727/62500)⟩, ⟨16, true, (20789/200000)⟩, ⟨178, true, (165077/1000000)⟩, ⟨579, true, (85719/500000)⟩, ⟨68, false, (241989/500000)⟩, ⟨689, true, (241927/1000000)⟩, ⟨168, true, (6603/40000)⟩, ⟨569, true, (156291/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [10, 8, 51, 55, 68, 27, 67], ⟨27, true, (60009/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 4,1, false⟩, [10, 46, 1, 52, 57, 19, 23], ⟨147, true, (169767/1000000)⟩⟩, ⟨.polynomial 30, [1, 68, 59], ⟨24, true, (153009/500000)⟩⟩, ⟨.polynomial 0, [67, 4, 19], ⟨15, true, (78719/250000)⟩⟩, ⟨.polynomial 33, [68, 65, 11], ⟨59, true, (342291/1000000)⟩⟩, ⟨.polynomial 1, [42, 6, 11], ⟨68, false, (483969/1000000)⟩⟩, ⟨.polynomial 1, [43, 7, 19], ⟨168, false, (90847/250000)⟩⟩, ⟨.polynomial 34, [44, 67, 9], ⟨17, false, (7733/15625)⟩⟩]
def state42 : List Endpoint := [⟨17, false, (7733/15625)⟩, ⟨168, false, (90847/250000)⟩, ⟨68, false, (483969/1000000)⟩, ⟨59, true, (342291/1000000)⟩, ⟨15, true, (78719/250000)⟩, ⟨24, true, (153009/500000)⟩, ⟨147, true, (169767/1000000)⟩, ⟨27, true, (60009/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨17, false, (7733/15625)⟩, ⟨168, false, (90847/250000)⟩, ⟨68, false, (483969/1000000)⟩, ⟨59, true, (342291/1000000)⟩, ⟨15, true, (78719/250000)⟩, ⟨24, true, (153009/500000)⟩, ⟨147, true, (169767/1000000)⟩, ⟨378, true, (7727/62500)⟩, ⟨16, true, (20789/200000)⟩, ⟨178, true, (165077/1000000)⟩, ⟨579, true, (85719/500000)⟩, ⟨689, true, (241927/1000000)⟩, ⟨68, true, (35707/125000)⟩, ⟨158, true, (4383/25000)⟩, ⟨589, true, (122863/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 21, 25, 27, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 36, [29, 7, 23], ⟨368, true, (4838/15625)⟩⟩, ⟨.polynomial 5, [40, 26, 39, 14, 20], ⟨189, true, (122497/1000000)⟩⟩, ⟨.polynomial 37, [10, 11, 41, 26, 2], ⟨168, true, (165081/1000000)⟩⟩, ⟨.polynomial 7, [11, 2, 15, 34, 4], ⟨36, true, (80837/500000)⟩⟩, ⟨.polynomial 8, [12, 27, 16, 28, 5], ⟨67, true, (24927/250000)⟩⟩, ⟨.polynomial 10, [46, 19, 40, 32, 23], ⟨489, true, (22549/200000)⟩⟩, ⟨.polynomial 11, [45, 29, 42, 3, 8], ⟨178, true, (165081/1000000)⟩⟩, ⟨.polynomial 13, [43, 18, 42, 30, 9], ⟨789, true, (22481/125000)⟩⟩]
def state43 : List Endpoint := [⟨789, true, (22481/125000)⟩, ⟨178, true, (165081/1000000)⟩, ⟨489, true, (22549/200000)⟩, ⟨67, true, (24927/250000)⟩, ⟨36, true, (80837/500000)⟩, ⟨168, true, (165081/1000000)⟩, ⟨189, true, (122497/1000000)⟩, ⟨368, true, (4838/15625)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 14, [11, 2, 43, 34, 28], ⟨589, true, (30719/250000)⟩⟩, ⟨.polynomial 43, [50, 34, 3, 13, 44, 37, 29], ⟨158, true, (175331/1000000)⟩⟩, ⟨.polynomial 40, [18, 5, 34], ⟨17, true, (296653/1000000)⟩⟩, ⟨.polynomial 25, [28, 47, 4], ⟨17, false, (123727/250000)⟩⟩, ⟨.polynomial 26, [7, 48, 35], ⟨68, true, (71427/250000)⟩⟩, ⟨.polynomial 41, [43, 20, 6], ⟨138, true, (381713/1000000)⟩⟩, ⟨.polynomial 42, [3, 36], ⟨127, true, (42743/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [3, 39, 10, 23, 18, 40, 25], ⟨569, true, (156319/1000000)⟩⟩]
def state44 : List Endpoint := [⟨569, true, (156319/1000000)⟩, ⟨127, true, (42743/250000)⟩, ⟨138, true, (381713/1000000)⟩, ⟨68, true, (71427/250000)⟩, ⟨17, false, (123727/250000)⟩, ⟨17, true, (296653/1000000)⟩, ⟨158, true, (175331/1000000)⟩, ⟨589, true, (30719/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [4, 40, 11, 24, 55, 9], ⟨168, true, (165083/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [5, 41, 12, 25, 52, 15, 9], ⟨689, true, (48387/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [35, 1, 5, 26, 35], ⟨68, false, (483961/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [0, 42, 55, 14, 22, 3, 10], ⟨579, true, (85733/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [1, 43, 56, 15, 59, 3], ⟨178, true, (33017/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [37, 3, 58, 8, 60, 59], ⟨16, true, (103951/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [37, 28, 7, 55, 56, 54, 8], ⟨378, true, (123633/1000000)⟩⟩, ⟨.polynomial 31, [19, 1, 54], ⟨13, true, (2869/8000)⟩⟩]
def state45 : List Endpoint := [⟨13, true, (2869/8000)⟩, ⟨378, true, (123633/1000000)⟩, ⟨16, true, (103951/1000000)⟩, ⟨178, true, (33017/200000)⟩, ⟨579, true, (85733/500000)⟩, ⟨68, false, (483961/1000000)⟩, ⟨689, true, (48387/200000)⟩, ⟨168, true, (165083/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 33, [64, 61, 8], ⟨59, true, (342319/1000000)⟩⟩, ⟨.polynomial 1, [42, 3, 8], ⟨68, false, (96791/200000)⟩⟩, ⟨.polynomial 1, [43, 4, 13], ⟨168, false, (36333/100000)⟩⟩, ⟨.polynomial 34, [44, 63, 6], ⟨17, false, (61863/125000)⟩⟩, ⟨.polynomial 44, [58, 5, 7], ⟨138, true, (190859/500000)⟩⟩, ⟨.polynomial 36, [58, 6, 52], ⟨368, true, (309633/1000000)⟩⟩, ⟨.polynomial 45, [72, 1, 6, 64, 51], ⟨123, true, (119621/1000000)⟩⟩, ⟨.polynomial 5, [70, 56, 69, 21, 50], ⟨189, true, (61249/500000)⟩⟩]
def state46 : List Endpoint := [⟨189, true, (61249/500000)⟩, ⟨123, true, (119621/1000000)⟩, ⟨368, true, (309633/1000000)⟩, ⟨138, true, (190859/500000)⟩, ⟨17, false, (61863/125000)⟩, ⟨168, false, (36333/100000)⟩, ⟨68, false, (96791/200000)⟩, ⟨59, true, (342319/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨189, true, (61249/500000)⟩, ⟨123, true, (119621/1000000)⟩, ⟨368, true, (309633/1000000)⟩, ⟨17, false, (61863/125000)⟩, ⟨168, false, (36333/100000)⟩, ⟨68, false, (96791/200000)⟩, ⟨59, true, (342319/1000000)⟩, ⟨16, true, (103951/1000000)⟩, ⟨178, true, (33017/200000)⟩, ⟨579, true, (85733/500000)⟩, ⟨689, true, (48387/200000)⟩, ⟨68, true, (71427/250000)⟩, ⟨589, true, (30719/250000)⟩, ⟨24, true, (153009/500000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 4, 5, 6, 7, 10, 11, 12, 14, 19, 23, 37, 48, 49, 50, 52, 55, 56, 57, 58, 59, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 37, [7, 8, 30, 19, 3], ⟨168, true, (5159/31250)⟩⟩, ⟨.polynomial 7, [8, 3, 12, 24, 5], ⟨36, true, (161719/1000000)⟩⟩, ⟨.polynomial 8, [9, 20, 13, 21, 6], ⟨67, true, (99739/1000000)⟩⟩, ⟨.polynomial 10, [35, 15, 29, 25, 19], ⟨489, true, (112749/1000000)⟩⟩, ⟨.polynomial 11, [34, 22, 31, 3, 9], ⟨178, true, (5159/31250)⟩⟩, ⟨.polynomial 13, [32, 15, 31, 23, 10], ⟨789, true, (35971/200000)⟩⟩, ⟨.polynomial 14, [12, 2, 32, 27, 23], ⟨589, true, (122881/1000000)⟩⟩, ⟨.polynomial 19, [5, 14, 30], ⟨13, true, (35867/100000)⟩⟩]
def state47 : List Endpoint := [⟨13, true, (35867/100000)⟩, ⟨589, true, (122881/1000000)⟩, ⟨789, true, (35971/200000)⟩, ⟨178, true, (5159/31250)⟩, ⟨489, true, (112749/1000000)⟩, ⟨67, true, (99739/1000000)⟩, ⟨36, true, (161719/1000000)⟩, ⟨168, true, (5159/31250)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 40, [15, 5, 27], ⟨17, true, (29669/100000)⟩⟩, ⟨.polynomial 24, [16, 24, 8], ⟨68, false, (9679/20000)⟩⟩, ⟨.polynomial 25, [25, 37, 5], ⟨17, false, (494901/1000000)⟩⟩, ⟨.polynomial 26, [8, 38, 29], ⟨68, true, (285739/1000000)⟩⟩, ⟨.polynomial 27, [14, 2], ⟨38, true, (32631/200000)⟩⟩, ⟨.polynomial 46, [45, 3], ⟨468, true, (147013/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 5,9, false⟩, [3, 33, 11, 21, 20, 34, 23], ⟨569, true, (39083/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [4, 34, 12, 22, 45, 10], ⟨168, true, (165089/1000000)⟩⟩]
def state48 : List Endpoint := [⟨168, true, (165089/1000000)⟩, ⟨569, true, (39083/250000)⟩, ⟨468, true, (147013/1000000)⟩, ⟨38, true, (32631/200000)⟩, ⟨68, true, (285739/1000000)⟩, ⟨17, false, (494901/1000000)⟩, ⟨68, false, (9679/20000)⟩, ⟨17, true, (29669/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [5, 35, 13, 23, 42, 16, 10], ⟨689, true, (12097/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,1, false⟩, [32, 1, 5, 24, 32], ⟨16, false, (302161/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [33, 2, 6, 25, 33], ⟨68, false, (483949/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [34, 3, 7, 26, 52, 20, 44], ⟨236, true, (103101/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [35, 15, 47, 11, 53, 21, 45], ⟨237, true, (96287/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 5,9, false⟩, [2, 39, 48, 18, 27, 6, 14], ⟨579, true, (85739/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 40, 49, 19, 52, 6], ⟨178, true, (16509/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [37, 6, 51, 11, 53, 52], ⟨16, true, (51977/500000)⟩⟩]
def state49 : List Endpoint := [⟨16, true, (51977/500000)⟩, ⟨178, true, (16509/100000)⟩, ⟨579, true, (85739/500000)⟩, ⟨237, true, (96287/1000000)⟩, ⟨236, true, (103101/1000000)⟩, ⟨68, false, (483949/1000000)⟩, ⟨16, false, (302161/1000000)⟩, ⟨689, true, (12097/50000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-35867/100000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-342319/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-103101/1000000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-147013/1000000),[])]
def factor7 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-39083/250000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-51977/500000),[])]
def factor9 : Polynomial := [(-1,[5, 6]), (1,[0, 6]), ((302161/1000000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-161719/1000000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-96287/1000000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-85739/500000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-29669/100000),[])]
def factor15 : Polynomial := [(-1,[5, 8]), (1,[0, 8]), ((494901/1000000),[])]
def factor16 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-16509/100000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-99739/1000000),[])]
def factor18 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-285739/1000000),[])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,3,8,4) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (-1,[11]), (1,[0]), (1,[3, 10]), ((-449/1000),[])]
def factor26 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-153009/500000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-32631/200000),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-309633/1000000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]),(-1,[3])]
def factor36 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (35867/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((35867/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (342319/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((342319/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨236, true, (103101/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((103101/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (147013/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((147013/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (39083/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((39083/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (51977/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((51977/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, false, (302161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,6)) ≤ (((302161/1000000):ℚ):ℝ) at he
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
  · have he := hb (⟨36, true, (161719/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((161719/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (96287/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((96287/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (85739/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((85739/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (29669/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((29669/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, false, (494901/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,7)) ≤ (((494901/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (16509/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((16509/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (99739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((99739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (285739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((285739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,3,8,4) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨24, true, (153009/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((153009/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (32631/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((32631/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (309633/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((309633/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((8423/62500),(45381/250000)), ((89751/500000),(89311/250000)), ((69183/100000),(55/64)), ((524633/1000000),(55/64)), ((667/1000),(55/64)), ((828267/1000000),(436641/500000)), ((36999/250000),(175869/500000)), ((431111/1000000),(124187/200000)), ((400429/1000000),(765221/1000000)), ((257313/1000000),(124427/250000)), ((936247/1000000),1), ((26163/125000),(284427/500000)), ((15741/125000),(317837/1000000)), ((959833/1000000),1)]

def box0 : Box := [((31/251),(36499/200000)), ((31/251),(31657/55000)), ((59541/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((163501/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((921661/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(93457/200000)⟩, ⟨0,2,true,(59541/125000)⟩, ⟨0,5,true,(106543/200000)⟩, ⟨1,10,true,(79179/100000)⟩, ⟨1,13,true,(163501/200000)⟩, ⟨2,0,false,(36499/200000)⟩, ⟨2,5,true,(163501/200000)⟩, ⟨2,10,true,(921661/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(36499/200000)), ((31/251),(31657/55000)), ((59541/125000),(220/251)), ((23343/55000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((31/251),(804761/1000000)), ((68461/500000),(158477/200000)), ((31/251),(220/251)), ((31/251),(220/251)), ((921661/1000000),1), ((31/251),(31657/55000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup1 : List Cut := [⟨3,4,true,(25703/50000)⟩, ⟨3,12,false,(24297/50000)⟩, ⟨4,4,true,(158277/250000)⟩, ⟨4,12,false,(91723/250000)⟩, ⟨4,13,true,(237331/250000)⟩, ⟨5,7,true,(68461/500000)⟩, ⟨6,6,false,(804761/1000000)⟩, ⟨7,7,false,(158477/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(36499/200000)), ((31/251),(31657/55000)), ((59541/125000),(220/251)), ((23343/55000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((27611/200000),(475837/1000000)), ((120481/500000),(126467/200000)), ((12313/31250),(4871/6250)), ((127873/1000000),(77227/100000)), ((921661/1000000),1), ((31/251),(31657/55000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup2 : List Cut := [⟨8,6,true,(27611/200000)⟩, ⟨9,6,false,(475837/1000000)⟩, ⟨10,7,false,(126467/200000)⟩, ⟨11,7,true,(120481/500000)⟩, ⟨12,9,true,(127873/1000000)⟩, ⟨13,9,false,(77227/100000)⟩, ⟨14,8,true,(12313/31250)⟩, ⟨15,8,false,(4871/6250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(36499/200000)), ((31/251),(31657/55000)), ((59541/125000),(220/251)), ((23343/55000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((35127/250000),(16109/40000)), ((102311/250000),(126467/200000)), ((12313/31250),(4871/6250)), ((43301/200000),(534337/1000000)), ((921661/1000000),1), ((31/251),(31657/55000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup3 : List Cut := [⟨16,9,false,(14821/25000)⟩, ⟨17,7,true,(50451/200000)⟩, ⟨18,9,false,(534337/1000000)⟩, ⟨19,6,false,(16109/40000)⟩, ⟨19,7,true,(73533/200000)⟩, ⟨20,6,true,(35127/250000)⟩, ⟨21,9,true,(43301/200000)⟩, ⟨22,7,true,(102311/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(36499/200000)), ((177987/1000000),(91723/250000)), ((158277/250000),(217911/250000)), ((519169/1000000),(220/251)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((35127/250000),(16109/40000)), ((102311/250000),(126467/200000)), ((12313/31250),(4871/6250)), ((43301/200000),(534337/1000000)), ((921661/1000000),1), ((157601/1000000),(31657/55000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup4 : List Cut := [⟨23,2,true,(158277/250000)⟩, ⟨24,1,false,(91723/250000)⟩, ⟨25,3,true,(427357/1000000)⟩, ⟨26,1,true,(177987/1000000)⟩, ⟨26,3,true,(519169/1000000)⟩, ⟨27,11,true,(151947/1000000)⟩, ⟨28,2,false,(217911/250000)⟩, ⟨29,11,true,(157601/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((16759/125000),(36499/200000)), ((177987/1000000),(91723/250000)), ((158277/250000),(217911/250000)), ((519169/1000000),(220/251)), ((158277/250000),(217911/250000)), ((163501/200000),(220/251)), ((146367/1000000),(2241/6250)), ((82847/200000),(62851/100000)), ((12313/31250),(4871/6250)), ((229939/1000000),(63087/125000)), ((921661/1000000),1), ((157601/1000000),(31657/55000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup5 : List Cut := [⟨10,6,false,(2241/6250)⟩, ⟨10,7,false,(62851/100000)⟩, ⟨18,9,false,(63087/125000)⟩, ⟨20,6,true,(146367/1000000)⟩, ⟨21,9,true,(229939/1000000)⟩, ⟨22,7,true,(82847/200000)⟩, ⟨23,4,false,(217911/250000)⟩, ⟨24,0,true,(16759/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((16759/125000),(36499/200000)), ((177987/1000000),(362041/1000000)), ((68759/100000),(174127/200000)), ((519169/1000000),(218881/250000)), ((158277/250000),(174127/200000)), ((163501/200000),(218881/250000)), ((146367/1000000),(2241/6250)), ((82847/200000),(62851/100000)), ((12313/31250),(4871/6250)), ((229939/1000000),(63087/125000)), ((921661/1000000),1), ((157601/1000000),(31657/55000)), ((125429/1000000),(45129/125000)), ((237331/250000),1)]
def cutGroup6 : List Cut := [⟨24,1,false,(362041/1000000)⟩, ⟨24,2,true,(68759/100000)⟩, ⟨30,2,false,(174127/200000)⟩, ⟨31,4,false,(174127/200000)⟩, ⟨32,3,false,(218881/250000)⟩, ⟨33,5,false,(218881/250000)⟩, ⟨33,12,false,(45129/125000)⟩, ⟨34,12,true,(125429/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((134267/1000000),(45381/250000)), ((89751/500000),(45129/125000)), ((68759/100000),(174127/200000)), ((524633/1000000),(174127/200000)), ((158277/250000),(174127/200000)), ((828267/1000000),(218881/250000)), ((146367/1000000),(2241/6250)), ((82847/200000),(62851/100000)), ((12313/31250),(4871/6250)), ((229939/1000000),(63087/125000)), ((936247/1000000),1), ((157601/1000000),(31657/55000)), ((125429/1000000),(45129/125000)), ((237331/250000),1)]
def cutGroup7 : List Cut := [⟨35,3,false,(174127/200000)⟩, ⟨36,0,true,(134267/1000000)⟩, ⟨36,1,false,(45129/125000)⟩, ⟨26,1,true,(89751/500000)⟩, ⟨26,3,true,(524633/1000000)⟩, ⟨2,0,false,(45381/250000)⟩, ⟨2,5,true,(828267/1000000)⟩, ⟨2,10,true,(936247/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((134267/1000000),(45381/250000)), ((89751/500000),(45129/125000)), ((68759/100000),(217393/250000)), ((524633/1000000),(174127/200000)), ((667/1000),(174127/200000)), ((828267/1000000),(875197/1000000)), ((146367/1000000),(2241/6250)), ((82847/200000),(62851/100000)), ((12313/31250),(4871/6250)), ((229939/1000000),(63087/125000)), ((936247/1000000),1), ((26163/125000),(11459/20000)), ((62731/500000),(329097/1000000)), ((959833/1000000),1)]
def cutGroup8 : List Cut := [⟨37,12,true,(62731/500000)⟩, ⟨28,2,false,(217393/250000)⟩, ⟨28,11,false,(11459/20000)⟩, ⟨4,4,true,(667/1000)⟩, ⟨4,5,false,(875197/1000000)⟩, ⟨4,12,false,(329097/1000000)⟩, ⟨4,13,true,(959833/1000000)⟩, ⟨29,11,true,(26163/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((134267/1000000),(45381/250000)), ((89751/500000),(45129/125000)), ((68759/100000),(217393/250000)), ((524633/1000000),(174127/200000)), ((667/1000),(174127/200000)), ((828267/1000000),(875197/1000000)), ((36999/250000),(175869/500000)), ((431111/1000000),(124187/200000)), ((400429/1000000),(765221/1000000)), ((257313/1000000),(124427/250000)), ((936247/1000000),1), ((26163/125000),(11459/20000)), ((62731/500000),(329097/1000000)), ((959833/1000000),1)]
def cutGroup9 : List Cut := [⟨10,6,false,(175869/500000)⟩, ⟨10,7,false,(124187/200000)⟩, ⟨14,8,true,(400429/1000000)⟩, ⟨15,8,false,(765221/1000000)⟩, ⟨18,9,false,(124427/250000)⟩, ⟨20,6,true,(36999/250000)⟩, ⟨21,9,true,(257313/1000000)⟩, ⟨22,7,true,(431111/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((8423/62500),(45381/250000)), ((89751/500000),(89311/250000)), ((69183/100000),(55/64)), ((524633/1000000),(174127/200000)), ((667/1000),(55/64)), ((828267/1000000),(436641/500000)), ((36999/250000),(175869/500000)), ((431111/1000000),(124187/200000)), ((400429/1000000),(765221/1000000)), ((257313/1000000),(124427/250000)), ((936247/1000000),1), ((26163/125000),(284427/500000)), ((62731/500000),(329097/1000000)), ((959833/1000000),1)]
def cutGroup10 : List Cut := [⟨23,4,false,(217393/250000)⟩, ⟨24,0,true,(8423/62500)⟩, ⟨24,1,false,(89311/250000)⟩, ⟨24,2,true,(69183/100000)⟩, ⟨30,2,false,(55/64)⟩, ⟨30,11,false,(284427/500000)⟩, ⟨31,4,false,(55/64)⟩, ⟨33,5,false,(436641/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨33,12,false,(317837/1000000)⟩, ⟨34,12,true,(15741/125000)⟩, ⟨35,3,false,(55/64)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hAFP hAEQ hAPS hAQR hBEQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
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
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  exact coordinate_bounds p hs hstate49

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,8) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) false, Bracket.fact (2,4,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) false :: Bracket.fact (2,4,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) false hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((-5580522481/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,4,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-8640605507/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-97436400449/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-211162520553/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-102855200389/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-18964875139/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((7180173463/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-127692235767/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-228263956151/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-6448790187/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-6493483679/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((2143727241/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((12478416867/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-25133096027/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,1,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-49105943443/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,1,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-12371796291/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-4821722383/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,7,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-237986064307/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-14394415577/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,7,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-26284633743/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (6,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  let tb22 := (Bracket.fact (7,9,8) false) :: (Bracket.fact (2,7,8) false) :: tb20
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨3, .central true, .hull 3, .hull 4, false, false⟩]) ht20 (by rfl)
  exact ht22

def seeds : List Endpoint := [⟨138, false, (16566739419/25000000000)⟩, ⟨358, false, (16114732241/50000000000)⟩, ⟨134, false, (86366072019/100000000000)⟩, ⟨345, false, (2108853/6400000)⟩, ⟨128, false, (102329570643/125000000000)⟩, ⟨246, false, (28946609843/50000000000)⟩, ⟨124, false, (435392832843/500000000000)⟩, ⟨123, false, (296860426593/500000000000)⟩, ⟨234, false, (7478603/12800000)⟩, ⟨89, false, (13372591103/15625000000)⟩, ⟨68, false, (14847999067/31250000000)⟩, ⟨18, false, (369257/500000)⟩, ⟨15, false, (4061827/6400000)⟩, ⟨14, false, (369257/500000)⟩, ⟨13, false, (4061827/6400000)⟩, ⟨35, false, (55/64)⟩, ⟨28, false, (7997382963/25000000000)⟩, ⟨12, false, (32978711927/125000000000)⟩, ⟨24, false, (105920550661/250000000000)⟩, ⟨23, false, (30853316613/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (160846411673/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (135993969/1000000000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33507320397/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (18154609/32000000)⟩, ⟨345, true, (9/64)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (291640252983/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (89974446913/125000000000)⟩, ⟨245, true, (13519179/64000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (72121852523/500000000000)⟩, ⟨234, true, (87767428469/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (23928844257/250000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (646743/1000000)⟩, ⟨45, true, (15100659/64000000)⟩, ⟨39, true, (280658234871/500000000000)⟩, ⟨38, true, (1388612317/7812500000)⟩, ⟨13, true, (44743620969/100000000000)⟩, ⟨35, true, (17183068977/25000000000)⟩, ⟨34, true, (8089766059/20000000000)⟩, ⟨28, true, (2180554637/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (58045830993/500000000000)⟩, ⟨25, true, (7662535327/31250000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (16566739419/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((16566739419/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (16114732241/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((16114732241/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (86366072019/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((86366072019/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (2108853/6400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((2108853/6400000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (102329570643/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((102329570643/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (28946609843/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((28946609843/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (435392832843/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((435392832843/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (296860426593/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((296860426593/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (7478603/12800000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((7478603/12800000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (13372591103/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((13372591103/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,8) false (14847999067/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 false
              [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((14847999067/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (369257/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((369257/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (4061827/6400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((4061827/6400000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (369257/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((369257/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (4061827/6400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((4061827/6400000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (55/64) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((55/64))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (7997382963/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((7997382963/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (32978711927/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((32978711927/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (105920550661/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((105920550661/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (30853316613/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((30853316613/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (160846411673/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-160846411673/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (135993969/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-135993969/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (33507320397/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-33507320397/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (18154609/32000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-18154609/32000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (9/64) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-9/64))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (291640252983/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-291640252983/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (89974446913/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-89974446913/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (13519179/64000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-13519179/64000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (72121852523/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-72121852523/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (87767428469/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-87767428469/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (23928844257/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-23928844257/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (646743/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-646743/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (15100659/64000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-15100659/64000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (280658234871/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-280658234871/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (1388612317/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-1388612317/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (44743620969/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-44743620969/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (17183068977/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-17183068977/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (8089766059/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-8089766059/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (2180554637/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-2180554637/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,1) true (58045830993/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 false
              [(-1,[1, 5]), (1,[0, 1])] ((-58045830993/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,5) true (7662535327/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-7662535327/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,6,8) 7
def clause : Clause := [[(1,[68]), (-1,[67]), (-1,[678]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,1,6,8,9⟩
def clause : Clause := [[(1,[16, 89]), (-1,[18, 69]), (-1,[19, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [[(1,[24, 347]), (-1,[34, 247]), (-1,[47, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,5,7⟩
def clause : Clause := [[(1,[24, 457]), (-1,[45, 247]), (-1,[47, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,6,8⟩
def clause : Clause := [[(1,[123, 168]), (-1,[126, 138]), (-1,[128, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,1,6,8⟩
def clause : Clause := [[(-1,[17, 678]), (1,[67, 178]), (-1,[78, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,2,1,6⟩
def clause : Clause := [[(-1,[28, 168]), (1,[18, 268]), (-1,[68, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,2,1,7⟩
def clause : Clause := [[(-1,[28, 178]), (1,[18, 278]), (-1,[78, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(-1,[18, 678]), (1,[68, 178]), (-1,[78, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(1,[68, 789]), (-1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 6 7 8
def clause : Clause := [[(-1,[367, 248]), (-1,[678, 234]), (1,[378, 246]), (-1,[368, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 1 0 4 5 7
def clause : Clause := [[(-1,[45, 127]), (-1,[457, 12]), (1,[57, 124]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 2 4 7
def clause : Clause := [[(-1,[24, 137]), (-1,[247, 13]), (-1,[47, 123]), (1,[27, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(1,[67, 138]), (-1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(1,[267, 138]), (-1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 4 1 8
def clause : Clause := [[(-1,[14, 678]), (-1,[148, 67]), (1,[18, 467]), (-1,[48, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (-1,[78]), (1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (-1,[378]), (1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,6,8) 7
def clause : Clause := [[(1,[268]), (-1,[267]), (-1,[678]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨1,0,6,7,8⟩
def clause : Clause := [[(-1,[16, 178]), (1,[17, 168]), (-1,[18, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (1,[57, 134]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 7 0 2 4 1
def clause : Clause := [[(-1,[24, 137]), (1,[124, 37]), (-1,[14, 237]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [[(-1,[123, 478]), (-1,[138, 247]), (1,[128, 347]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (-1,[278]), (1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨6,2,1,7,8⟩
def clause : Clause := [[(-1,[126, 678]), (1,[267, 168]), (-1,[268, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,1,8)
def clause : Clause := [[(-1,[14]), (1,[18]), (-1,[48]), (1,[148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 1 6 0 2 4 7
def clause : Clause := [[(-1,[24, 167]), (-1,[247, 16]), (-1,[47, 126]), (1,[27, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [53, 50, 21], ⟨17, true, (56343/200000)⟩⟩, ⟨.polynomial 1, [11, 48, 21], ⟨67, false, (18071/62500)⟩⟩, ⟨.polynomial 2, [46, 40, 32], ⟨123, true, (330243/1000000)⟩⟩, ⟨.polynomial 3, [63, 51, 62, 52, 12], ⟨36, true, (202299/1000000)⟩⟩, ⟨.polynomial 4, [56, 52, 55, 53, 13], ⟨16, true, (10573/100000)⟩⟩, ⟨.polynomial 5, [68, 45, 61, 50, 23], ⟨347, true, (127317/1000000)⟩⟩, ⟨.polynomial 6, [64, 46, 62, 48, 24], ⟨457, true, (49079/500000)⟩⟩, ⟨.polynomial 7, [64, 47, 63, 48, 25], ⟨147, true, (7499/25000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (7499/25000)⟩, ⟨457, true, (49079/500000)⟩, ⟨347, true, (127317/1000000)⟩, ⟨16, true, (10573/100000)⟩, ⟨36, true, (202299/1000000)⟩, ⟨123, true, (330243/1000000)⟩, ⟨67, false, (18071/62500)⟩, ⟨17, true, (56343/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [42, 32, 41, 33, 11], ⟨148, true, (39701/200000)⟩⟩, ⟨.polynomial 9, [61, 31, 60, 32, 21], ⟨189, true, (74417/500000)⟩⟩, ⟨.polynomial 10, [48, 38, 46, 40, 17], ⟨168, true, (15241/100000)⟩⟩, ⟨.polynomial 11, [10, 31, 58, 32, 9], ⟨178, true, (60263/500000)⟩⟩, ⟨.polynomial 12, [76, 1, 61, 48, 23], ⟨268, true, (290983/1000000)⟩⟩, ⟨.polynomial 13, [77, 1, 60, 49, 24], ⟨278, true, (110169/1000000)⟩⟩, ⟨.polynomial 14, [66, 34, 61, 3, 24], ⟨178, true, (16567/100000)⟩⟩, ⟨.polynomial 15, [64, 5, 61, 4, 26], ⟨689, true, (3989/20000)⟩⟩]
def state1 : List Endpoint := [⟨689, true, (3989/20000)⟩, ⟨178, true, (16567/100000)⟩, ⟨278, true, (110169/1000000)⟩, ⟨268, true, (290983/1000000)⟩, ⟨178, true, (60263/500000)⟩, ⟨168, true, (15241/100000)⟩, ⟨189, true, (74417/500000)⟩, ⟨148, true, (39701/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [63, 0, 62, 36, 26], ⟨789, true, (87439/500000)⟩⟩, ⟨.polynomial 17, [60, 8, 53, 50, 17], ⟨248, true, (25051/200000)⟩⟩, ⟨.polynomial 18, [15, 72, 48, 85, 56, 80, 30], ⟨236, true, (185039/1000000)⟩⟩, ⟨.polynomial 19, [80, 59, 48, 87, 18, 64, 25], ⟨37, true, (33593/250000)⟩⟩, ⟨.polynomial 20, [47, 2, 40, 65, 46, 60, 25], ⟨378, true, (93137/1000000)⟩⟩, ⟨.polynomial 21, [79, 58, 14, 87, 77, 60, 27], ⟨57, true, (75489/500000)⟩⟩, ⟨.polynomial 22, [90, 51, 62, 83, 78, 19, 24], ⟨27, true, (14223/125000)⟩⟩, ⟨.polynomial 23, [43, 84, 70, 53, 72, 52, 23], ⟨67, true, (23/200)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (23/200)⟩, ⟨27, true, (14223/125000)⟩, ⟨57, true, (75489/500000)⟩, ⟨378, true, (93137/1000000)⟩, ⟨37, true, (33593/250000)⟩, ⟨236, true, (185039/1000000)⟩, ⟨248, true, (25051/200000)⟩, ⟨789, true, (87439/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [44, 21, 10, 54, 11, 53, 24], ⟨267, true, (20529/200000)⟩⟩, ⟨.polynomial 25, [82, 45, 16, 1, 80, 46, 36], ⟨467, true, (4609/31250)⟩⟩, ⟨.polynomial 26, [3, 82, 66], ⟨24, true, (37473/125000)⟩⟩, ⟨.polynomial 26, [45, 4, 83], ⟨247, false, (216899/1000000)⟩⟩, ⟨.polynomial 27, [23, 4, 49], ⟨17, true, (31373/100000)⟩⟩, ⟨.polynomial 28, [5, 76, 49], ⟨68, true, (301/1000)⟩⟩, ⟨.polynomial 29, [11, 68, 60], ⟨123, true, (371039/1000000)⟩⟩, ⟨.polynomial 30, [69, 6, 52], ⟨127, true, (57729/200000)⟩⟩]
def state3 : List Endpoint := [⟨127, true, (57729/200000)⟩, ⟨123, true, (371039/1000000)⟩, ⟨68, true, (301/1000)⟩, ⟨17, true, (31373/100000)⟩, ⟨247, false, (216899/1000000)⟩, ⟨24, true, (37473/125000)⟩, ⟨467, true, (4609/31250)⟩, ⟨267, true, (20529/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨127, true, (57729/200000)⟩, ⟨123, true, (371039/1000000)⟩, ⟨68, true, (301/1000)⟩, ⟨17, true, (31373/100000)⟩, ⟨247, false, (216899/1000000)⟩, ⟨24, true, (37473/125000)⟩, ⟨467, true, (4609/31250)⟩, ⟨267, true, (20529/200000)⟩, ⟨67, true, (23/200)⟩, ⟨27, true, (14223/125000)⟩, ⟨57, true, (75489/500000)⟩, ⟨378, true, (93137/1000000)⟩, ⟨37, true, (33593/250000)⟩, ⟨789, true, (87439/500000)⟩, ⟨178, true, (16567/100000)⟩, ⟨189, true, (74417/500000)⟩, ⟨147, true, (7499/25000)⟩, ⟨347, true, (127317/1000000)⟩, ⟨16, true, (10573/100000)⟩, ⟨36, true, (202299/1000000)⟩, ⟨138, false, (16566739419/25000000000)⟩, ⟨358, false, (16114732241/50000000000)⟩, ⟨134, false, (86366072019/100000000000)⟩, ⟨128, false, (102329570643/125000000000)⟩, ⟨124, false, (435392832843/500000000000)⟩, ⟨123, false, (296860426593/500000000000)⟩, ⟨234, false, (7478603/12800000)⟩, ⟨89, false, (13372591103/15625000000)⟩, ⟨18, false, (369257/500000)⟩, ⟨14, false, (369257/500000)⟩, ⟨13, false, (4061827/6400000)⟩, ⟨35, false, (55/64)⟩, ⟨28, false, (7997382963/25000000000)⟩, ⟨12, false, (32978711927/125000000000)⟩, ⟨24, false, (105920550661/250000000000)⟩, ⟨23, false, (30853316613/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (160846411673/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (135993969/1000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33507320397/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (9/64)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (87767428469/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (646743/1000000)⟩, ⟨45, true, (15100659/64000000)⟩, ⟨13, true, (44743620969/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (58045830993/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 22, 24, 26, 27, 28, 32, 33, 34, 36, 38, 39, 40, 41, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 61, 62, 63, 64, 65, 67, 68, 70, 72, 75, 77, 78, 79, 80, 83, 84, 87, 88, 89, 90, 93, 97, 98, 101] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [42, 11, 36], ⟨368, true, (279137/1000000)⟩⟩, ⟨.polynomial 32, [60, 35], ⟨248, true, (3269/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,1, false⟩, [36, 53, 62, 11, 35, 31], ⟨17, false, (118053/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,1, false⟩, [37, 54, 63, 12, 68, 27], ⟨127, false, (463021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [35, 49, 14, 16, 63, 51, 44], ⟨478, true, (14141/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [35, 49, 23, 24, 67, 53, 46], ⟨456, true, (37853/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [3, 43, 14, 24, 64, 20], ⟨168, true, (86887/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [4, 44, 15, 25, 61, 22, 20], ⟨689, true, (262033/1000000)⟩⟩]
def state4 : List Endpoint := [⟨689, true, (262033/1000000)⟩, ⟨168, true, (86887/500000)⟩, ⟨456, true, (37853/250000)⟩, ⟨478, true, (14141/125000)⟩, ⟨127, false, (463021/1000000)⟩, ⟨17, false, (118053/250000)⟩, ⟨248, true, (3269/20000)⟩, ⟨368, true, (279137/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [36, 1, 10, 26, 36], ⟨68, false, (45901/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [37, 2, 11, 27, 75, 10, 61], ⟨236, true, (206321/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [38, 24, 65, 13, 76, 11, 62], ⟨237, true, (128013/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [2, 47, 66, 19, 73, 5, 51], ⟨457, true, (133797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 48, 67, 20, 70, 5], ⟨178, true, (175819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [40, 5, 69, 15, 71, 70], ⟨16, true, (108121/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 0,2, true⟩, [39, 58, 64, 4, 49, 47], ⟨26, false, (200509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 2,4, true⟩, [40, 59, 65, 5, 68, 39], ⟨246, false, (142623/250000)⟩⟩]
def state5 : List Endpoint := [⟨246, false, (142623/250000)⟩, ⟨26, false, (200509/1000000)⟩, ⟨16, true, (108121/1000000)⟩, ⟨178, true, (175819/1000000)⟩, ⟨457, true, (133797/1000000)⟩, ⟨237, true, (128013/1000000)⟩, ⟨236, true, (206321/1000000)⟩, ⟨68, false, (45901/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 3,4, true⟩, [41, 60, 66, 6, 42, 38], ⟨346, false, (342307/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [41, 33, 17, 68, 15, 66], ⟨278, true, (128299/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [2, 24, 25, 69, 70, 65, 17], ⟨378, true, (123343/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [15, 56, 26, 69, 43, 23], ⟨246, false, (141137/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [16, 57, 27, 70, 69, 7], ⟨168, true, (174707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [4, 27, 63, 38, 87, 26, 85], ⟨27, true, (12109/100000)⟩⟩, ⟨.polynomial 33, [0, 82, 73], ⟨24, true, (30709/100000)⟩⟩, ⟨.polynomial 34, [83, 78, 18], ⟨48, true, (37391/125000)⟩⟩]
def state6 : List Endpoint := [⟨48, true, (37391/125000)⟩, ⟨24, true, (30709/100000)⟩, ⟨27, true, (12109/100000)⟩, ⟨168, true, (174707/1000000)⟩, ⟨246, false, (141137/250000)⟩, ⟨378, true, (123343/1000000)⟩, ⟨278, true, (128299/1000000)⟩, ⟨346, false, (342307/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨48, true, (37391/125000)⟩, ⟨24, true, (30709/100000)⟩, ⟨168, true, (174707/1000000)⟩, ⟨246, false, (141137/250000)⟩, ⟨378, true, (123343/1000000)⟩, ⟨278, true, (128299/1000000)⟩, ⟨26, false, (200509/1000000)⟩, ⟨16, true, (108121/1000000)⟩, ⟨178, true, (175819/1000000)⟩, ⟨457, true, (133797/1000000)⟩, ⟨237, true, (128013/1000000)⟩, ⟨236, true, (206321/1000000)⟩, ⟨689, true, (262033/1000000)⟩, ⟨478, true, (14141/125000)⟩, ⟨68, true, (301/1000)⟩, ⟨267, true, (20529/200000)⟩, ⟨189, true, (74417/500000)⟩, ⟨147, true, (7499/25000)⟩, ⟨347, true, (127317/1000000)⟩, ⟨138, false, (16566739419/25000000000)⟩, ⟨358, false, (16114732241/50000000000)⟩, ⟨134, false, (86366072019/100000000000)⟩, ⟨128, false, (102329570643/125000000000)⟩, ⟨124, false, (435392832843/500000000000)⟩, ⟨89, false, (13372591103/15625000000)⟩, ⟨18, false, (369257/500000)⟩, ⟨35, false, (55/64)⟩, ⟨28, false, (7997382963/25000000000)⟩, ⟨24, false, (105920550661/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (160846411673/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (135993969/1000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33507320397/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (646743/1000000)⟩, ⟨45, true, (15100659/64000000)⟩, ⟨13, true, (44743620969/100000000000)⟩, ⟨12, true, (58045830993/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 16, 19, 26, 31, 39, 40, 41, 44, 45, 46, 47, 48, 51, 52, 55, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 85, 86, 87, 89, 90] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [25, 7, 2], ⟨68, false, (227843/500000)⟩⟩, ⟨.polynomial 36, [26, 47, 9], ⟨17, false, (93939/200000)⟩⟩, ⟨.polynomial 2, [13, 44, 39], ⟨123, true, (392321/1000000)⟩⟩, ⟨.polynomial 37, [18, 8, 32], ⟨268, true, (40493/125000)⟩⟩, ⟨.polynomial 38, [40, 8, 12], ⟨138, true, (196081/500000)⟩⟩, ⟨.polynomial 39, [40, 9, 34], ⟨368, true, (309343/1000000)⟩⟩, ⟨.polynomial 40, [13, 14, 55, 36, 4], ⟨168, true, (35577/200000)⟩⟩, ⟨.polynomial 14, [56, 36, 53, 0, 6], ⟨178, true, (177941/1000000)⟩⟩]
def state7 : List Endpoint := [⟨178, true, (177941/1000000)⟩, ⟨168, true, (35577/200000)⟩, ⟨368, true, (309343/1000000)⟩, ⟨138, true, (196081/500000)⟩, ⟨268, true, (40493/125000)⟩, ⟨123, true, (392321/1000000)⟩, ⟨17, false, (93939/200000)⟩, ⟨68, false, (227843/500000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 16, [54, 20, 53, 37, 7], ⟨789, true, (97557/500000)⟩⟩, ⟨.polynomial 41, [49, 41, 4, 42, 29], ⟨148, true, (102993/500000)⟩⟩, ⟨.polynomial 22, [11, 46, 53, 63, 60, 7, 31], ⟨27, true, (123493/1000000)⟩⟩, ⟨.polynomial 42, [63, 47, 20, 64, 61, 50, 32], ⟨57, true, (33377/200000)⟩⟩, ⟨.polynomial 23, [41, 65, 58, 49, 26, 48, 31], ⟨67, true, (14761/125000)⟩⟩, ⟨.polynomial 24, [42, 10, 18, 50, 9, 49, 32], ⟨267, true, (118527/1000000)⟩⟩, ⟨.polynomial 43, [15, 50, 65, 24, 68, 32, 37], ⟨37, true, (144847/1000000)⟩⟩, ⟨.polynomial 44, [12, 28, 10, 58, 59, 32, 37], ⟨347, true, (66421/500000)⟩⟩]
def state8 : List Endpoint := [⟨347, true, (66421/500000)⟩, ⟨37, true, (144847/1000000)⟩, ⟨267, true, (118527/1000000)⟩, ⟨67, true, (14761/125000)⟩, ⟨57, true, (33377/200000)⟩, ⟨27, true, (123493/1000000)⟩, ⟨148, true, (102993/500000)⟩, ⟨789, true, (97557/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 25, [67, 45, 6, 3, 16, 46, 41], ⟨467, true, (152049/1000000)⟩⟩, ⟨.polynomial 26, [6, 67, 60], ⟨24, true, (309493/1000000)⟩⟩, ⟨.polynomial 27, [25, 5, 48], ⟨17, true, (319209/1000000)⟩⟩, ⟨.polynomial 45, [44, 65, 11], ⟨17, false, (467573/1000000)⟩⟩, ⟨.polynomial 28, [7, 66, 49], ⟨68, true, (38011/125000)⟩⟩, ⟨.polynomial 30, [63, 7, 51], ⟨127, true, (304527/1000000)⟩⟩, ⟨.polynomial 46, [8, 27, 51], ⟨268, true, (169913/500000)⟩⟩, ⟨.polynomial 32, [23, 51], ⟨248, true, (87621/500000)⟩⟩]
def state9 : List Endpoint := [⟨248, true, (87621/500000)⟩, ⟨268, true, (169913/500000)⟩, ⟨127, true, (304527/1000000)⟩, ⟨68, true, (38011/125000)⟩, ⟨17, false, (467573/1000000)⟩, ⟨17, true, (319209/1000000)⟩, ⟨24, true, (309493/1000000)⟩, ⟨467, true, (152049/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [50, 62, 12, 9, 24, 64, 57], ⟨478, true, (57653/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [5, 55, 12, 32, 77, 59, 34], ⟨456, true, (154669/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [6, 56, 13, 33, 75, 18], ⟨168, true, (179183/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [7, 57, 14, 34, 72, 43, 18], ⟨689, true, (4187/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [53, 1, 7, 35, 53], ⟨68, false, (45121/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [54, 2, 8, 36, 84, 26, 73], ⟨236, true, (216247/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [55, 22, 76, 11, 85, 27, 74], ⟨237, true, (130693/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [2, 60, 77, 18, 83, 5, 64], ⟨457, true, (67587/500000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (67587/500000)⟩, ⟨237, true, (130693/1000000)⟩, ⟨236, true, (216247/1000000)⟩, ⟨68, false, (45121/100000)⟩, ⟨689, true, (4187/15625)⟩, ⟨168, true, (179183/1000000)⟩, ⟨456, true, (154669/1000000)⟩, ⟨478, true, (57653/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 61, 78, 19, 81, 5], ⟨178, true, (179973/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [57, 5, 80, 12, 82, 81], ⟨16, true, (13557/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [57, 51, 12, 77, 10, 75], ⟨278, true, (33851/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [38, 18, 21, 78, 79, 75, 29], ⟨378, true, (64319/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [58, 9, 13, 78, 59, 12], ⟨246, false, (140339/250000)⟩⟩, ⟨.polynomial 34, [87, 83, 12], ⟨48, true, (150653/500000)⟩⟩, ⟨.polynomial 35, [63, 4, 11], ⟨68, false, (3607/8000)⟩⟩, ⟨.polynomial 35, [64, 5, 18], ⟨168, false, (32597/100000)⟩⟩]
def state11 : List Endpoint := [⟨168, false, (32597/100000)⟩, ⟨68, false, (3607/8000)⟩, ⟨48, true, (150653/500000)⟩, ⟨246, false, (140339/250000)⟩, ⟨378, true, (64319/500000)⟩, ⟨278, true, (33851/250000)⟩, ⟨16, true, (13557/125000)⟩, ⟨178, true, (179973/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨168, false, (32597/100000)⟩, ⟨68, false, (3607/8000)⟩, ⟨48, true, (150653/500000)⟩, ⟨246, false, (140339/250000)⟩, ⟨378, true, (64319/500000)⟩, ⟨278, true, (33851/250000)⟩, ⟨16, true, (13557/125000)⟩, ⟨178, true, (179973/1000000)⟩, ⟨457, true, (67587/500000)⟩, ⟨237, true, (130693/1000000)⟩, ⟨236, true, (216247/1000000)⟩, ⟨689, true, (4187/15625)⟩, ⟨478, true, (57653/500000)⟩, ⟨68, true, (38011/125000)⟩, ⟨24, true, (309493/1000000)⟩, ⟨347, true, (66421/500000)⟩, ⟨267, true, (118527/1000000)⟩, ⟨26, false, (200509/1000000)⟩, ⟨189, true, (74417/500000)⟩, ⟨147, true, (7499/25000)⟩, ⟨138, false, (16566739419/25000000000)⟩, ⟨358, false, (16114732241/50000000000)⟩, ⟨134, false, (86366072019/100000000000)⟩, ⟨128, false, (102329570643/125000000000)⟩, ⟨124, false, (435392832843/500000000000)⟩, ⟨89, false, (13372591103/15625000000)⟩, ⟨18, false, (369257/500000)⟩, ⟨35, false, (55/64)⟩, ⟨28, false, (7997382963/25000000000)⟩, ⟨24, false, (105920550661/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (160846411673/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (135993969/1000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33507320397/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (646743/1000000)⟩, ⟨45, true, (15100659/64000000)⟩, ⟨13, true, (44743620969/100000000000)⟩, ⟨12, true, (58045830993/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 19, 22, 24, 26, 46, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 36, [26, 47, 7], ⟨17, false, (465541/1000000)⟩⟩, ⟨.polynomial 2, [11, 44, 39], ⟨123, true, (402247/1000000)⟩⟩, ⟨.polynomial 37, [18, 7, 32], ⟨268, true, (346931/1000000)⟩⟩, ⟨.polynomial 38, [40, 7, 10], ⟨138, true, (401611/1000000)⟩⟩, ⟨.polynomial 39, [40, 8, 34], ⟨368, true, (157319/500000)⟩⟩, ⟨.polynomial 40, [11, 12, 55, 36, 4], ⟨168, true, (90283/500000)⟩⟩, ⟨.polynomial 47, [49, 36, 3, 37, 6], ⟨267, true, (125513/1000000)⟩⟩, ⟨.polynomial 14, [57, 37, 54, 1, 8], ⟨178, true, (22549/125000)⟩⟩]
def state12 : List Endpoint := [⟨178, true, (22549/125000)⟩, ⟨267, true, (125513/1000000)⟩, ⟨168, true, (90283/500000)⟩, ⟨368, true, (157319/500000)⟩, ⟨138, true, (401611/1000000)⟩, ⟨268, true, (346931/1000000)⟩, ⟨123, true, (402247/1000000)⟩, ⟨17, false, (465541/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 16, [55, 19, 54, 38, 9], ⟨789, true, (9921/50000)⟩⟩, ⟨.polynomial 41, [50, 42, 5, 43, 30], ⟨148, true, (208713/1000000)⟩⟩, ⟨.polynomial 22, [24, 47, 54, 64, 61, 8, 32], ⟨27, true, (124821/1000000)⟩⟩, ⟨.polynomial 42, [64, 48, 19, 65, 62, 51, 33], ⟨57, true, (83799/500000)⟩⟩, ⟨.polynomial 23, [42, 66, 59, 50, 25, 49, 32], ⟨67, true, (118521/1000000)⟩⟩, ⟨.polynomial 43, [27, 50, 65, 22, 68, 28, 37], ⟨37, true, (147831/1000000)⟩⟩, ⟨.polynomial 44, [12, 26, 10, 58, 59, 33, 37], ⟨347, true, (136357/1000000)⟩⟩, ⟨.polynomial 25, [67, 45, 5, 2, 17, 46, 41], ⟨467, true, (152881/1000000)⟩⟩]
def state13 : List Endpoint := [⟨467, true, (152881/1000000)⟩, ⟨347, true, (136357/1000000)⟩, ⟨37, true, (147831/1000000)⟩, ⟨67, true, (118521/1000000)⟩, ⟨57, true, (83799/500000)⟩, ⟨27, true, (124821/1000000)⟩, ⟨148, true, (208713/1000000)⟩, ⟨789, true, (9921/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [5, 67, 60], ⟨24, true, (310821/1000000)⟩⟩, ⟨.polynomial 48, [69, 19, 43], ⟨148, true, (41907/200000)⟩⟩, ⟨.polynomial 27, [24, 5, 49], ⟨17, true, (319977/1000000)⟩⟩, ⟨.polynomial 45, [45, 66, 11], ⟨17, false, (232561/500000)⟩⟩, ⟨.polynomial 28, [7, 67, 50], ⟨68, true, (304521/1000000)⟩⟩, ⟨.polynomial 30, [64, 14, 52], ⟨127, true, (311513/1000000)⟩⟩, ⟨.polynomial 46, [15, 27, 52], ⟨268, true, (353917/1000000)⟩⟩, ⟨.polynomial 32, [25, 52], ⟨248, true, (88259/500000)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (88259/500000)⟩, ⟨268, true, (353917/1000000)⟩, ⟨127, true, (311513/1000000)⟩, ⟨68, true, (304521/1000000)⟩, ⟨17, false, (232561/500000)⟩, ⟨17, true, (319977/1000000)⟩, ⟨148, true, (41907/200000)⟩, ⟨24, true, (310821/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [51, 63, 12, 10, 26, 65, 58], ⟨478, true, (57771/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [5, 56, 12, 31, 78, 60, 33], ⟨456, true, (38883/250000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [6, 57, 13, 32, 76, 18], ⟨168, true, (90413/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [7, 58, 14, 33, 73, 45, 18], ⟨689, true, (1347/5000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [54, 1, 7, 34, 54], ⟨68, false, (28077/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [55, 2, 8, 35, 85, 27, 74], ⟨236, true, (44103/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [56, 22, 77, 11, 86, 28, 75], ⟨237, true, (131943/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [2, 61, 78, 18, 84, 5, 65], ⟨457, true, (67769/500000)⟩⟩]
def state15 : List Endpoint := [⟨457, true, (67769/500000)⟩, ⟨237, true, (131943/1000000)⟩, ⟨236, true, (44103/200000)⟩, ⟨68, false, (28077/62500)⟩, ⟨689, true, (1347/5000)⟩, ⟨168, true, (90413/500000)⟩, ⟨456, true, (38883/250000)⟩, ⟨478, true, (57771/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨457, true, (67769/500000)⟩, ⟨237, true, (131943/1000000)⟩, ⟨236, true, (44103/200000)⟩, ⟨68, false, (28077/62500)⟩, ⟨689, true, (1347/5000)⟩, ⟨168, true, (90413/500000)⟩, ⟨478, true, (57771/500000)⟩, ⟨248, true, (88259/500000)⟩, ⟨268, true, (353917/1000000)⟩, ⟨127, true, (311513/1000000)⟩, ⟨68, true, (304521/1000000)⟩, ⟨148, true, (41907/200000)⟩, ⟨24, true, (310821/1000000)⟩, ⟨467, true, (152881/1000000)⟩, ⟨347, true, (136357/1000000)⟩, ⟨67, true, (118521/1000000)⟩, ⟨267, true, (125513/1000000)⟩, ⟨368, true, (157319/500000)⟩, ⟨246, false, (140339/250000)⟩, ⟨26, false, (200509/1000000)⟩, ⟨189, true, (74417/500000)⟩, ⟨147, true, (7499/25000)⟩, ⟨138, false, (16566739419/25000000000)⟩, ⟨134, false, (86366072019/100000000000)⟩, ⟨128, false, (102329570643/125000000000)⟩, ⟨124, false, (435392832843/500000000000)⟩, ⟨89, false, (13372591103/15625000000)⟩, ⟨18, false, (369257/500000)⟩, ⟨35, false, (55/64)⟩, ⟨28, false, (7997382963/25000000000)⟩, ⟨24, false, (105920550661/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (135993969/1000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33507320397/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (646743/1000000)⟩, ⟨45, true, (15100659/64000000)⟩, ⟨13, true, (44743620969/100000000000)⟩, ⟨12, true, (58045830993/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 25, 27, 35, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 31, 47, 15, 50, 5], ⟨178, true, (90553/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [27, 5, 49, 11, 51, 50], ⟨16, true, (108503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [27, 23, 11, 46, 9, 44], ⟨278, true, (68633/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [28, 24, 12, 47, 28], ⟨147, false, (466273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [22, 17, 20, 48, 49, 45, 21], ⟨378, true, (64859/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [29, 10, 13, 48, 30, 12], ⟨246, false, (69933/125000)⟩⟩, ⟨.polynomial 34, [57, 53, 12], ⟨48, true, (150771/500000)⟩⟩, ⟨.polynomial 0, [5, 22, 39], ⟨17, true, (40003/125000)⟩⟩]
def state16 : List Endpoint := [⟨17, true, (40003/125000)⟩, ⟨48, true, (150771/500000)⟩, ⟨246, false, (69933/125000)⟩, ⟨378, true, (64859/500000)⟩, ⟨147, false, (466273/1000000)⟩, ⟨278, true, (68633/500000)⟩, ⟨16, true, (108503/1000000)⟩, ⟨178, true, (90553/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 35, [35, 6, 13], ⟨68, false, (89837/200000)⟩⟩, ⟨.polynomial 35, [36, 7, 19], ⟨168, false, (32549/100000)⟩⟩, ⟨.polynomial 36, [37, 57, 9], ⟨17, false, (58051/125000)⟩⟩, ⟨.polynomial 2, [13, 54, 49], ⟨123, true, (81303/200000)⟩⟩, ⟨.polynomial 37, [28, 9, 43], ⟨268, true, (355779/1000000)⟩⟩, ⟨.polynomial 38, [50, 8, 12], ⟨138, true, (25239/62500)⟩⟩, ⟨.polynomial 39, [50, 9, 45], ⟨368, true, (157859/500000)⟩⟩, ⟨.polynomial 40, [13, 14, 65, 47, 4], ⟨168, true, (18129/100000)⟩⟩]
def state17 : List Endpoint := [⟨168, true, (18129/100000)⟩, ⟨368, true, (157859/500000)⟩, ⟨138, true, (25239/62500)⟩, ⟨268, true, (355779/1000000)⟩, ⟨123, true, (81303/200000)⟩, ⟨17, false, (58051/125000)⟩, ⟨168, false, (32549/100000)⟩, ⟨68, false, (89837/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 47, [59, 47, 3, 48, 6], ⟨267, true, (64113/500000)⟩⟩, ⟨.polynomial 49, [68, 26, 9, 61, 13], ⟨27, true, (62981/500000)⟩⟩, ⟨.polynomial 14, [68, 49, 65, 2, 9], ⟨178, true, (181221/1000000)⟩⟩, ⟨.polynomial 16, [66, 23, 65, 50, 10], ⟨789, true, (199463/1000000)⟩⟩, ⟨.polynomial 42, [73, 57, 20, 74, 71, 60, 43], ⟨57, true, (167787/1000000)⟩⟩, ⟨.polynomial 23, [52, 75, 68, 59, 31, 58, 43], ⟨67, true, (59291/500000)⟩⟩, ⟨.polynomial 43, [34, 59, 74, 23, 77, 36, 47], ⟨37, true, (14937/100000)⟩⟩, ⟨.polynomial 44, [11, 29, 9, 67, 68, 44, 47], ⟨347, true, (137327/1000000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (137327/1000000)⟩, ⟨37, true, (14937/100000)⟩, ⟨67, true, (59291/500000)⟩, ⟨57, true, (167787/1000000)⟩, ⟨789, true, (199463/1000000)⟩, ⟨178, true, (181221/1000000)⟩, ⟨27, true, (62981/500000)⟩, ⟨267, true, (64113/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 25, [76, 55, 35, 2, 17, 56, 51], ⟨467, true, (7653/50000)⟩⟩, ⟨.polynomial 26, [7, 76, 69], ⟨24, true, (155981/500000)⟩⟩, ⟨.polynomial 48, [78, 19, 53], ⟨148, true, (209771/1000000)⟩⟩, ⟨.polynomial 27, [25, 5, 59], ⟨17, true, (64017/200000)⟩⟩, ⟨.polynomial 45, [55, 75, 9], ⟨17, false, (464293/1000000)⟩⟩, ⟨.polynomial 28, [7, 76, 60], ⟨68, true, (152291/500000)⟩⟩, ⟨.polynomial 30, [73, 13, 62], ⟨127, true, (157113/500000)⟩⟩, ⟨.polynomial 46, [14, 28, 62], ⟨268, true, (89623/250000)⟩⟩]
def state19 : List Endpoint := [⟨268, true, (89623/250000)⟩, ⟨127, true, (157113/500000)⟩, ⟨68, true, (152291/500000)⟩, ⟨17, false, (464293/1000000)⟩, ⟨17, true, (64017/200000)⟩, ⟨148, true, (209771/1000000)⟩, ⟨24, true, (155981/500000)⟩, ⟨467, true, (7653/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [25, 62], ⟨248, true, (11041/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [61, 72, 12, 10, 26, 74, 67], ⟨478, true, (7223/62500)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [5, 66, 12, 32, 87, 69, 34], ⟨456, true, (77883/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [6, 67, 13, 33, 85, 16], ⟨168, true, (181361/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [7, 68, 14, 34, 82, 56, 16], ⟨689, true, (33733/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [64, 1, 7, 35, 64], ⟨68, false, (8973/20000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [65, 2, 8, 36, 94, 26, 83], ⟨236, true, (222301/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [66, 20, 86, 11, 95, 27, 84], ⟨237, true, (414/3125)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (414/3125)⟩, ⟨236, true, (222301/1000000)⟩, ⟨68, false, (8973/20000)⟩, ⟨689, true, (33733/125000)⟩, ⟨168, true, (181361/1000000)⟩, ⟨456, true, (77883/500000)⟩, ⟨478, true, (7223/62500)⟩, ⟨248, true, (11041/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨237, true, (414/3125)⟩, ⟨236, true, (222301/1000000)⟩, ⟨68, false, (8973/20000)⟩, ⟨689, true, (33733/125000)⟩, ⟨168, true, (181361/1000000)⟩, ⟨456, true, (77883/500000)⟩, ⟨478, true, (7223/62500)⟩, ⟨248, true, (11041/62500)⟩, ⟨268, true, (89623/250000)⟩, ⟨127, true, (157113/500000)⟩, ⟨68, true, (152291/500000)⟩, ⟨148, true, (209771/1000000)⟩, ⟨24, true, (155981/500000)⟩, ⟨467, true, (7653/50000)⟩, ⟨347, true, (137327/1000000)⟩, ⟨67, true, (59291/500000)⟩, ⟨267, true, (64113/500000)⟩, ⟨368, true, (157859/500000)⟩, ⟨246, false, (69933/125000)⟩, ⟨26, false, (200509/1000000)⟩, ⟨189, true, (74417/500000)⟩, ⟨147, true, (7499/25000)⟩, ⟨138, false, (16566739419/25000000000)⟩, ⟨134, false, (86366072019/100000000000)⟩, ⟨128, false, (102329570643/125000000000)⟩, ⟨124, false, (435392832843/500000000000)⟩, ⟨89, false, (13372591103/15625000000)⟩, ⟨18, false, (369257/500000)⟩, ⟨35, false, (55/64)⟩, ⟨28, false, (7997382963/25000000000)⟩, ⟨24, false, (105920550661/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (135993969/1000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33507320397/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (646743/1000000)⟩, ⟨45, true, (15100659/64000000)⟩, ⟨13, true, (44743620969/100000000000)⟩, ⟨12, true, (58045830993/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 18, 23, 25, 34, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [2, 31, 47, 15, 53, 5, 34], ⟨457, true, (67821/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 32, 48, 16, 51, 5], ⟨178, true, (45363/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [28, 5, 50, 12, 52, 51], ⟨16, true, (10851/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [28, 24, 12, 47, 10, 45], ⟨278, true, (68933/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [29, 25, 13, 48, 29], ⟨147, false, (11589/25000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [23, 18, 21, 49, 50, 46, 22], ⟨378, true, (65011/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [30, 10, 14, 49, 31, 13], ⟨246, false, (558879/1000000)⟩⟩, ⟨.polynomial 34, [58, 54, 13], ⟨48, true, (4712/15625)⟩⟩]
def state21 : List Endpoint := [⟨48, true, (4712/15625)⟩, ⟨246, false, (558879/1000000)⟩, ⟨378, true, (65011/500000)⟩, ⟨147, false, (11589/25000)⟩, ⟨278, true, (68933/500000)⟩, ⟨16, true, (10851/100000)⟩, ⟨178, true, (45363/250000)⟩, ⟨457, true, (67821/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 0, [5, 23, 40], ⟨17, true, (80023/250000)⟩⟩, ⟨.polynomial 35, [36, 6, 13], ⟨68, false, (448643/1000000)⟩⟩, ⟨.polynomial 35, [37, 7, 20], ⟨168, false, (162711/500000)⟩⟩, ⟨.polynomial 36, [38, 58, 9], ⟨17, false, (232031/500000)⟩⟩, ⟨.polynomial 2, [13, 55, 50], ⟨123, true, (408301/1000000)⟩⟩, ⟨.polynomial 37, [29, 9, 44], ⟨268, true, (89773/250000)⟩⟩, ⟨.polynomial 38, [51, 8, 12], ⟨138, true, (202237/500000)⟩⟩, ⟨.polynomial 39, [51, 9, 46], ⟨368, true, (158011/500000)⟩⟩]
def state22 : List Endpoint := [⟨368, true, (158011/500000)⟩, ⟨138, true, (202237/500000)⟩, ⟨268, true, (89773/250000)⟩, ⟨123, true, (408301/1000000)⟩, ⟨17, false, (232031/500000)⟩, ⟨168, false, (162711/500000)⟩, ⟨68, false, (448643/1000000)⟩, ⟨17, true, (80023/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [13, 14, 66, 48, 4], ⟨168, true, (45377/250000)⟩⟩, ⟨.polynomial 47, [60, 48, 3, 49, 6], ⟨267, true, (323/2500)⟩⟩, ⟨.polynomial 49, [69, 27, 9, 62, 13], ⟨27, true, (127257/1000000)⟩⟩, ⟨.polynomial 14, [69, 50, 66, 2, 9], ⟨178, true, (36297/200000)⟩⟩, ⟨.polynomial 16, [67, 23, 66, 51, 10], ⟨789, true, (199801/1000000)⟩⟩, ⟨.polynomial 42, [74, 58, 20, 75, 72, 61, 44], ⟨57, true, (167841/1000000)⟩⟩, ⟨.polynomial 23, [53, 76, 69, 60, 32, 59, 44], ⟨67, true, (118591/1000000)⟩⟩, ⟨.polynomial 43, [35, 60, 75, 23, 78, 37, 48], ⟨37, true, (7501/50000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (7501/50000)⟩, ⟨67, true, (118591/1000000)⟩, ⟨57, true, (167841/1000000)⟩, ⟨789, true, (199801/1000000)⟩, ⟨178, true, (36297/200000)⟩, ⟨27, true, (127257/1000000)⟩, ⟨267, true, (323/2500)⟩, ⟨168, true, (45377/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 44, [11, 30, 9, 68, 69, 45, 48], ⟨347, true, (68833/500000)⟩⟩, ⟨.polynomial 25, [77, 56, 36, 2, 17, 57, 52], ⟨467, true, (9569/62500)⟩⟩, ⟨.polynomial 26, [7, 77, 70], ⟨24, true, (313257/1000000)⟩⟩, ⟨.polynomial 48, [79, 19, 54], ⟨148, true, (209797/1000000)⟩⟩, ⟨.polynomial 27, [25, 5, 60], ⟨17, true, (320101/1000000)⟩⟩, ⟨.polynomial 45, [56, 76, 9], ⟨17, false, (464029/1000000)⟩⟩, ⟨.polynomial 28, [7, 77, 61], ⟨68, true, (304591/1000000)⟩⟩, ⟨.polynomial 30, [74, 13, 63], ⟨127, true, (197/625)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (197/625)⟩, ⟨68, true, (304591/1000000)⟩, ⟨17, false, (464029/1000000)⟩, ⟨17, true, (320101/1000000)⟩, ⟨148, true, (209797/1000000)⟩, ⟨24, true, (313257/1000000)⟩, ⟨467, true, (9569/62500)⟩, ⟨347, true, (68833/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 46, [14, 28, 63], ⟨268, true, (180033/500000)⟩⟩, ⟨.polynomial 32, [25, 63], ⟨248, true, (176671/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [62, 73, 12, 10, 26, 75, 68], ⟨478, true, (11557/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 4,5, false⟩, [5, 67, 12, 32, 88, 70, 34], ⟨456, true, (31167/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [6, 68, 13, 33, 86, 16], ⟨168, true, (181529/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 8,9, false⟩, [7, 69, 14, 34, 83, 57, 16], ⟨689, true, (270013/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [65, 1, 7, 35, 65], ⟨68, false, (17939/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [66, 19, 86, 10, 95, 26, 84], ⟨237, true, (26541/200000)⟩⟩]
def state25 : List Endpoint := [⟨237, true, (26541/200000)⟩, ⟨68, false, (17939/40000)⟩, ⟨689, true, (270013/1000000)⟩, ⟨168, true, (181529/1000000)⟩, ⟨456, true, (31167/200000)⟩, ⟨478, true, (11557/100000)⟩, ⟨248, true, (176671/1000000)⟩, ⟨268, true, (180033/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨237, true, (26541/200000)⟩, ⟨68, false, (17939/40000)⟩, ⟨689, true, (270013/1000000)⟩, ⟨168, true, (181529/1000000)⟩, ⟨456, true, (31167/200000)⟩, ⟨478, true, (11557/100000)⟩, ⟨248, true, (176671/1000000)⟩, ⟨268, true, (180033/500000)⟩, ⟨127, true, (197/625)⟩, ⟨68, true, (304591/1000000)⟩, ⟨148, true, (209797/1000000)⟩, ⟨24, true, (313257/1000000)⟩, ⟨467, true, (9569/62500)⟩, ⟨347, true, (68833/500000)⟩, ⟨67, true, (118591/1000000)⟩, ⟨267, true, (323/2500)⟩, ⟨368, true, (158011/500000)⟩, ⟨246, false, (558879/1000000)⟩, ⟨26, false, (200509/1000000)⟩, ⟨147, true, (7499/25000)⟩, ⟨138, false, (16566739419/25000000000)⟩, ⟨134, false, (86366072019/100000000000)⟩, ⟨128, false, (102329570643/125000000000)⟩, ⟨124, false, (435392832843/500000000000)⟩, ⟨89, false, (13372591103/15625000000)⟩, ⟨18, false, (369257/500000)⟩, ⟨35, false, (55/64)⟩, ⟨28, false, (7997382963/25000000000)⟩, ⟨24, false, (105920550661/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (33507320397/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (646743/1000000)⟩, ⟨45, true, (15100659/64000000)⟩, ⟨13, true, (44743620969/100000000000)⟩, ⟨12, true, (58045830993/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 17, 22, 24, 33, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 0,2, true⟩, [1, 29, 43, 14, 18, 27], ⟨27, false, (114401/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,5, false⟩, [2, 30, 44, 15, 50, 5, 33], ⟨457, true, (135673/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 31, 45, 16, 48, 5], ⟨178, true, (181557/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,1, true⟩, [27, 5, 47, 12, 49, 48], ⟨16, true, (108511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [27, 23, 12, 45, 10, 43], ⟨278, true, (138069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [28, 24, 13, 46, 28], ⟨147, false, (231293/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [23, 18, 21, 47, 48, 44, 22], ⟨378, true, (130111/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [29, 10, 14, 47, 30, 13], ⟨246, false, (558699/1000000)⟩⟩]
def state26 : List Endpoint := [⟨246, false, (558699/1000000)⟩, ⟨378, true, (130111/1000000)⟩, ⟨147, false, (231293/500000)⟩, ⟨278, true, (138069/1000000)⟩, ⟨16, true, (108511/1000000)⟩, ⟨178, true, (181557/1000000)⟩, ⟨457, true, (135673/1000000)⟩, ⟨27, false, (114401/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 34, [55, 51, 13], ⟨48, true, (30157/100000)⟩⟩, ⟨.polynomial 0, [5, 23, 39], ⟨17, true, (160051/500000)⟩⟩, ⟨.polynomial 35, [35, 6, 13], ⟨68, false, (224237/500000)⟩⟩, ⟨.polynomial 35, [36, 7, 20], ⟨168, false, (81353/250000)⟩⟩, ⟨.polynomial 36, [37, 55, 9], ⟨17, false, (463957/1000000)⟩⟩, ⟨.polynomial 37, [28, 8, 42], ⟨268, true, (360269/1000000)⟩⟩, ⟨.polynomial 39, [47, 7, 43], ⟨368, true, (316111/1000000)⟩⟩, ⟨.polynomial 40, [11, 12, 61, 45, 2], ⟨168, true, (90787/500000)⟩⟩]
def state27 : List Endpoint := [⟨168, true, (90787/500000)⟩, ⟨368, true, (316111/1000000)⟩, ⟨268, true, (360269/1000000)⟩, ⟨17, false, (463957/1000000)⟩, ⟨168, false, (81353/250000)⟩, ⟨68, false, (224237/500000)⟩, ⟨17, true, (160051/500000)⟩, ⟨48, true, (30157/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [56, 45, 2, 46, 4], ⟨267, true, (6477/50000)⟩⟩, ⟨.polynomial 49, [64, 25, 7, 58, 11], ⟨27, true, (127723/1000000)⟩⟩, ⟨.polynomial 14, [64, 47, 61, 2, 7], ⟨178, true, (181567/1000000)⟩⟩, ⟨.polynomial 42, [68, 53, 17, 69, 66, 56, 40], ⟨57, true, (167857/1000000)⟩⟩, ⟨.polynomial 23, [49, 70, 63, 55, 29, 54, 40], ⟨67, true, (1853/15625)⟩⟩, ⟨.polynomial 43, [32, 55, 69, 21, 72, 34, 44], ⟨37, true, (15037/100000)⟩⟩, ⟨.polynomial 50, [33, 52, 63, 18, 69, 62, 21], ⟨146, true, (41847/200000)⟩⟩, ⟨.polynomial 25, [71, 52, 33, 2, 14, 53, 48], ⟨467, true, (153109/1000000)⟩⟩]
def state28 : List Endpoint := [⟨467, true, (153109/1000000)⟩, ⟨146, true, (41847/200000)⟩, ⟨37, true, (15037/100000)⟩, ⟨67, true, (1853/15625)⟩, ⟨57, true, (167857/1000000)⟩, ⟨178, true, (181567/1000000)⟩, ⟨27, true, (127723/1000000)⟩, ⟨267, true, (6477/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨467, true, (153109/1000000)⟩, ⟨146, true, (41847/200000)⟩, ⟨37, true, (15037/100000)⟩, ⟨67, true, (1853/15625)⟩, ⟨57, true, (167857/1000000)⟩, ⟨178, true, (181567/1000000)⟩, ⟨27, true, (127723/1000000)⟩, ⟨267, true, (6477/50000)⟩, ⟨368, true, (316111/1000000)⟩, ⟨48, true, (30157/100000)⟩, ⟨246, false, (558699/1000000)⟩, ⟨278, true, (138069/1000000)⟩, ⟨16, true, (108511/1000000)⟩, ⟨26, false, (200509/1000000)⟩, ⟨128, false, (102329570643/125000000000)⟩, ⟨124, false, (435392832843/500000000000)⟩, ⟨18, false, (369257/500000)⟩, ⟨35, false, (55/64)⟩, ⟨28, false, (7997382963/25000000000)⟩, ⟨24, false, (105920550661/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (646743/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 9, 15, 16, 19, 20, 42, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 76] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 26, [6, 36, 30], ⟨24, true, (313723/1000000)⟩⟩, ⟨.polynomial 48, [38, 10, 17], ⟨148, true, (209799/1000000)⟩⟩, ⟨.polynomial 27, [14, 5, 23], ⟨17, true, (320103/1000000)⟩⟩, ⟨.polynomial 45, [19, 35, 8], ⟨17, false, (463947/1000000)⟩⟩, ⟨.polynomial 28, [7, 36, 24], ⟨68, true, (19037/62500)⟩⟩, ⟨.polynomial 30, [34, 12, 26], ⟨127, true, (15777/50000)⟩⟩, ⟨.polynomial 46, [13, 17, 26], ⟨268, true, (360609/1000000)⟩⟩, ⟨.polynomial 32, [16, 26], ⟨248, true, (5521/31250)⟩⟩]
def state29 : List Endpoint := [⟨248, true, (5521/31250)⟩, ⟨268, true, (360609/1000000)⟩, ⟨127, true, (15777/50000)⟩, ⟨68, true, (19037/62500)⟩, ⟨17, false, (463947/1000000)⟩, ⟨17, true, (320103/1000000)⟩, ⟨148, true, (209799/1000000)⟩, ⟨24, true, (313723/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [25, 34, 12, 10, 17, 35, 31], ⟨478, true, (115571/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [5, 30, 12, 21, 44, 14], ⟨168, true, (181581/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [26, 0, 5, 22, 26], ⟨68, false, (224211/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 1,8, false⟩, [27, 1, 6, 23, 27], ⟨168, false, (325411/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 0,2, true⟩, [1, 32, 44, 15, 25, 30], ⟨27, false, (228791/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,1, false⟩, [2, 33, 45, 16, 50, 14, 11], ⟨147, true, (7503/25000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [3, 34, 46, 17, 49, 4], ⟨178, true, (18159/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [30, 1, 9, 45, 7, 43], ⟨278, true, (69069/500000)⟩⟩]
def state30 : List Endpoint := [⟨278, true, (69069/500000)⟩, ⟨178, true, (18159/100000)⟩, ⟨147, true, (7503/25000)⟩, ⟨27, false, (228791/1000000)⟩, ⟨168, false, (325411/1000000)⟩, ⟨68, false, (224211/500000)⟩, ⟨168, true, (181581/1000000)⟩, ⟨478, true, (115571/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [31, 2, 10, 46, 31], ⟨147, false, (231123/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [27, 17, 24, 47, 48, 44, 25], ⟨378, true, (65069/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [32, 8, 11, 47, 33, 10], ⟨246, false, (558643/1000000)⟩⟩, ⟨.polynomial 34, [55, 51, 10], ⟨48, true, (301571/1000000)⟩⟩, ⟨.polynomial 36, [36, 52, 5], ⟨17, false, (115981/250000)⟩⟩, ⟨.polynomial 37, [28, 5, 41], ⟨268, true, (180339/500000)⟩⟩, ⟨.polynomial 39, [46, 4, 42], ⟨368, true, (158069/500000)⟩⟩, ⟨.polynomial 40, [35, 8, 58, 44, 2], ⟨168, true, (36319/200000)⟩⟩]
def state31 : List Endpoint := [⟨168, true, (36319/200000)⟩, ⟨368, true, (158069/500000)⟩, ⟨268, true, (180339/500000)⟩, ⟨17, false, (115981/250000)⟩, ⟨48, true, (301571/1000000)⟩, ⟨246, false, (558643/1000000)⟩, ⟨378, true, (65069/500000)⟩, ⟨147, false, (231123/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 47, [53, 44, 2, 45, 12], ⟨267, true, (129657/1000000)⟩⟩, ⟨.polynomial 49, [61, 19, 22, 55, 8], ⟨27, true, (63943/500000)⟩⟩, ⟨.polynomial 14, [61, 46, 58, 2, 15], ⟨178, true, (181593/1000000)⟩⟩, ⟨.polynomial 50, [26, 48, 57, 39, 63, 56, 14], ⟨146, true, (104717/500000)⟩⟩, ⟨.polynomial 26, [2, 64, 58], ⟨24, true, (156943/500000)⟩⟩, ⟨.polynomial 48, [66, 9, 45], ⟨148, true, (1049/5000)⟩⟩, ⟨.polynomial 45, [46, 62, 3], ⟨17, false, (463921/1000000)⟩⟩, ⟨.polynomial 30, [60, 6, 52], ⟨127, true, (315657/1000000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (315657/1000000)⟩, ⟨17, false, (463921/1000000)⟩, ⟨148, true, (1049/5000)⟩, ⟨24, true, (156943/500000)⟩, ⟨146, true, (104717/500000)⟩, ⟨178, true, (181593/1000000)⟩, ⟨27, true, (63943/500000)⟩, ⟨267, true, (129657/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 46, [7, 16, 52], ⟨268, true, (72159/200000)⟩⟩, ⟨.polynomial 32, [13, 52], ⟨248, true, (176673/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 1,8, true⟩, [3, 55, 37, 46, 69, 7], ⟨168, true, (181597/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,8, true⟩, [51, 0, 30, 47, 51], ⟨68, false, (224203/500000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 0,2, true⟩, [0, 56, 68, 39, 49, 54], ⟨27, false, (57197/250000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,1, false⟩, [1, 57, 69, 40, 74, 9, 7], ⟨147, true, (300229/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [2, 58, 70, 41, 73, 3], ⟨178, true, (181599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [54, 1, 7, 69, 5, 67], ⟨278, true, (69081/500000)⟩⟩]
def state33 : List Endpoint := [⟨278, true, (69081/500000)⟩, ⟨178, true, (181599/1000000)⟩, ⟨147, true, (300229/1000000)⟩, ⟨27, false, (57197/250000)⟩, ⟨68, false, (224203/500000)⟩, ⟨168, true, (181597/1000000)⟩, ⟨248, true, (176673/1000000)⟩, ⟨268, true, (72159/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨278, true, (69081/500000)⟩, ⟨178, true, (181599/1000000)⟩, ⟨147, true, (300229/1000000)⟩, ⟨27, false, (57197/250000)⟩, ⟨168, true, (181597/1000000)⟩, ⟨248, true, (176673/1000000)⟩, ⟨268, true, (72159/200000)⟩, ⟨127, true, (315657/1000000)⟩, ⟨148, true, (1049/5000)⟩, ⟨24, true, (156943/500000)⟩, ⟨267, true, (129657/1000000)⟩, ⟨368, true, (158069/500000)⟩, ⟨48, true, (301571/1000000)⟩, ⟨246, false, (558643/1000000)⟩, ⟨168, false, (325411/1000000)⟩, ⟨68, true, (19037/62500)⟩, ⟨17, true, (320103/1000000)⟩, ⟨467, true, (153109/1000000)⟩, ⟨67, true, (1853/15625)⟩, ⟨16, true, (108511/1000000)⟩, ⟨26, false, (200509/1000000)⟩, ⟨128, false, (102329570643/125000000000)⟩, ⟨124, false, (435392832843/500000000000)⟩, ⟨18, false, (369257/500000)⟩, ⟨28, false, (7997382963/25000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (646743/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 15, 17, 20, 21, 28, 35, 37, 40, 43, 52, 53, 54, 55, 56, 58, 60, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [22, 2, 7, 33, 22], ⟨147, false, (462129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [14, 18, 11, 34, 35, 31, 12], ⟨378, true, (65073/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [23, 6, 8, 34, 24, 7], ⟨246, false, (279313/500000)⟩⟩, ⟨.polynomial 36, [26, 38, 4], ⟨17, false, (92783/200000)⟩⟩, ⟨.polynomial 37, [14, 4, 29], ⟨268, true, (360819/1000000)⟩⟩, ⟨.polynomial 39, [33, 3, 30], ⟨368, true, (158073/500000)⟩⟩, ⟨.polynomial 40, [25, 7, 44, 32, 2], ⟨168, true, (181601/1000000)⟩⟩, ⟨.polynomial 47, [39, 32, 2, 33, 21], ⟨267, true, (64849/500000)⟩⟩]
def state34 : List Endpoint := [⟨267, true, (64849/500000)⟩, ⟨168, true, (181601/1000000)⟩, ⟨368, true, (158073/500000)⟩, ⟨268, true, (360819/1000000)⟩, ⟨17, false, (92783/200000)⟩, ⟨246, false, (279313/500000)⟩, ⟨378, true, (65073/500000)⟩, ⟨147, false, (462129/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 49, [47, 15, 24, 41, 7], ⟨27, true, (127941/1000000)⟩⟩, ⟨.polynomial 50, [18, 35, 42, 28, 48, 41, 12], ⟨146, true, (209503/1000000)⟩⟩, ⟨.polynomial 26, [1, 49, 43], ⟨24, true, (313941/1000000)⟩⟩, ⟨.polynomial 51, [30, 34, 4], ⟨68, false, (224201/500000)⟩⟩, ⟨.polynomial 30, [44, 4, 38], ⟨127, true, (157849/500000)⟩⟩, ⟨.polynomial 46, [5, 13, 38], ⟨268, true, (18043/50000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 0,2, true⟩, [2, 39, 49, 32, 34, 38], ⟨27, false, (228787/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,1, false⟩, [3, 40, 50, 33, 55, 5, 23], ⟨147, true, (150133/500000)⟩⟩]
def state35 : List Endpoint := [⟨147, true, (150133/500000)⟩, ⟨27, false, (228787/1000000)⟩, ⟨268, true, (18043/50000)⟩, ⟨127, true, (157849/500000)⟩, ⟨68, false, (224201/500000)⟩, ⟨24, true, (313941/1000000)⟩, ⟨146, true, (209503/1000000)⟩, ⟨27, true, (127941/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [4, 41, 51, 34, 54, 9], ⟨178, true, (90801/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [39, 1, 4, 50, 22, 48], ⟨278, true, (13817/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [40, 2, 5, 51, 40], ⟨147, false, (57761/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [16, 36, 11, 52, 53, 49, 13], ⟨378, true, (130149/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,4, true⟩, [41, 13, 6, 52, 42, 25], ⟨246, false, (279311/500000)⟩⟩, ⟨.polynomial 36, [44, 56, 4], ⟨17, false, (57989/125000)⟩⟩, ⟨.polynomial 37, [14, 4, 47], ⟨268, true, (90217/250000)⟩⟩, ⟨.polynomial 39, [51, 3, 48], ⟨368, true, (316149/1000000)⟩⟩]
def state36 : List Endpoint := [⟨368, true, (316149/1000000)⟩, ⟨268, true, (90217/250000)⟩, ⟨17, false, (57989/125000)⟩, ⟨246, false, (279311/500000)⟩, ⟨378, true, (130149/1000000)⟩, ⟨147, false, (57761/125000)⟩, ⟨278, true, (13817/100000)⟩, ⟨178, true, (90801/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 40, [43, 7, 62, 50, 2], ⟨168, true, (181603/1000000)⟩⟩, ⟨.polynomial 47, [57, 50, 2, 51, 39], ⟨267, true, (8107/62500)⟩⟩, ⟨.polynomial 49, [65, 13, 42, 59, 7], ⟨27, true, (127961/1000000)⟩⟩, ⟨.polynomial 50, [16, 53, 60, 46, 66, 59, 12], ⟨146, true, (104763/500000)⟩⟩, ⟨.polynomial 26, [1, 67, 61], ⟨24, true, (313961/1000000)⟩⟩, ⟨.polynomial 51, [48, 52, 4], ⟨68, false, (1121/2500)⟩⟩, ⟨.polynomial 30, [62, 4, 56], ⟨127, true, (4933/15625)⟩⟩, ⟨.barycentric ⟨(0,8,6), 7, 4,1, false⟩, [1, 56, 66, 49, 71, 3, 39], ⟨147, true, (300279/1000000)⟩⟩]
def state37 : List Endpoint := [⟨147, true, (300279/1000000)⟩, ⟨127, true, (4933/15625)⟩, ⟨68, false, (1121/2500)⟩, ⟨24, true, (313961/1000000)⟩, ⟨146, true, (104763/500000)⟩, ⟨27, true, (127961/1000000)⟩, ⟨267, true, (8107/62500)⟩, ⟨168, true, (181603/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨147, true, (300279/1000000)⟩, ⟨127, true, (4933/15625)⟩, ⟨68, false, (1121/2500)⟩, ⟨24, true, (313961/1000000)⟩, ⟨267, true, (8107/62500)⟩, ⟨168, true, (181603/1000000)⟩, ⟨368, true, (316149/1000000)⟩, ⟨246, false, (279311/500000)⟩, ⟨27, false, (228787/1000000)⟩, ⟨248, true, (176673/1000000)⟩, ⟨48, true, (301571/1000000)⟩, ⟨168, false, (325411/1000000)⟩, ⟨68, true, (19037/62500)⟩, ⟨17, true, (320103/1000000)⟩, ⟨467, true, (153109/1000000)⟩, ⟨67, true, (1853/15625)⟩, ⟨16, true, (108511/1000000)⟩, ⟨124, false, (435392832843/500000000000)⟩, ⟨18, false, (369257/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 6, 7, 8, 11, 17, 37, 44, 46, 47, 48, 49, 50, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,6), 7, 1,8, true⟩, [2, 19, 29, 15, 32, 5], ⟨178, true, (181603/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [18, 1, 2, 28, 10, 26], ⟨278, true, (138173/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [19, 2, 3, 29, 19], ⟨147, false, (231037/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [10, 17, 7, 30, 31, 27, 9], ⟨378, true, (2603/20000)⟩⟩, ⟨.polynomial 36, [22, 33, 3], ⟨17, false, (463911/1000000)⟩⟩, ⟨.polynomial 37, [9, 3, 24], ⟨268, true, (72177/200000)⟩⟩, ⟨.polynomial 39, [28, 2, 25], ⟨368, true, (6323/20000)⟩⟩, ⟨.polynomial 47, [33, 26, 1, 27, 18], ⟨267, true, (32429/250000)⟩⟩]
def state38 : List Endpoint := [⟨267, true, (32429/250000)⟩, ⟨368, true, (6323/20000)⟩, ⟨268, true, (72177/200000)⟩, ⟨17, false, (463911/1000000)⟩, ⟨378, true, (2603/20000)⟩, ⟨147, false, (231037/500000)⟩, ⟨278, true, (138173/1000000)⟩, ⟨178, true, (181603/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 49, [41, 9, 21, 35, 5], ⟨27, true, (3999/31250)⟩⟩, ⟨.polynomial 50, [12, 29, 36, 25, 42, 35, 17], ⟨146, true, (41907/200000)⟩⟩, ⟨.polynomial 26, [1, 43, 37], ⟨24, true, (19623/62500)⟩⟩, ⟨.polynomial 52, [38, 3, 25], ⟨246, true, (15033/40000)⟩⟩, ⟨.polynomial 30, [38, 4, 32], ⟨127, true, (78929/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [30, 3, 39, 1, 30], ⟨146, false, (401961/1000000)⟩⟩]
def state39 : List Endpoint := [⟨146, false, (401961/1000000)⟩, ⟨127, true, (78929/250000)⟩, ⟨246, true, (15033/40000)⟩, ⟨24, true, (19623/62500)⟩, ⟨146, true, (41907/200000)⟩, ⟨27, true, (3999/31250)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-19623/62500),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-301571/1000000),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-6323/20000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-320103/1000000),[])]
def factor10 : Polynomial := [(-1,[5, 8]), (1,[0, 8]), ((463911/1000000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-19037/62500),[])]
def factor15 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-78929/250000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation24
def terms : SignedPoly := earSupportTerms (1,6,3,8,4) true (85849/62500)
end CoordinateRelation24
def factor24 : Polynomial := [((-401961/1000000),[11]), ((971623/1000000),[5, 10]), ((-971623/1000000),[5]), ((401961/1000000),[3, 10]), ((85849/62500),[7]), ((-85849/62500),[3, 6]), ((85849/62500),[6, 11]), ((-85849/62500),[7, 10])]
def factor25 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (19623/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((19623/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (301571/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((301571/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨368, true, (6323/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((6323/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (320103/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((320103/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, false, (463911/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,7)) ≤ (((463911/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (19037/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((19037/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (78929/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((78929/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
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
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := ear_support_clause hs 1 6 3 8 4 true (3049/10000) (2811/5000) (3049/10000) (85849/62500)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (6,3,8) true (2811/5000) (6323/20000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨368, true, (6323/20000)⟩) (by decide +kernel)))
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (401961/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((401961/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,1,8)) :=
      Bracket.read_sound (b := (4,1,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor24
    norm_num [CoordinateRelation24.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((145783/1000000),(176279/1000000)), ((102089/500000),(15727/50000)), ((2927/4000),(837267/1000000)), ((619459/1000000),(837267/1000000)), ((28141/40000),(837267/1000000)), ((104797/125000),(434429/500000)), ((17257/100000),(71381/250000)), ((235321/500000),(146317/250000)), ((462149/1000000),(671261/1000000)), ((295981/1000000),(446893/1000000)), ((19121/20000),1), ((4262/15625),(497563/1000000)), ((128617/1000000),(130929/500000)), ((486529/500000),1)]

def box0 : Box := [((13679/100000),(89641/500000)), ((48847/250000),(347047/1000000)), ((69183/100000),(55/64)), ((112631/200000),(55/64)), ((667/1000),(55/64)), ((83079/100000),(436641/500000)), ((36999/250000),(175869/500000)), ((431111/1000000),(124187/200000)), ((400429/1000000),(765221/1000000)), ((257313/1000000),(124427/250000)), ((29447/31250),1), ((26163/125000),(139451/250000)), ((15741/125000),(317837/1000000)), ((959833/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(13679/100000)⟩, ⟨0,1,false,(347047/1000000)⟩, ⟨1,1,true,(48847/250000)⟩, ⟨1,3,true,(112631/200000)⟩, ⟨2,11,false,(139451/250000)⟩, ⟨3,0,false,(89641/500000)⟩, ⟨3,5,true,(83079/100000)⟩, ⟨3,10,true,(29447/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((13679/100000),(89641/500000)), ((48847/250000),(347047/1000000)), ((69183/100000),(856939/1000000)), ((112631/200000),(55/64)), ((337943/500000),(55/64)), ((83079/100000),(436571/500000)), ((36999/250000),(175869/500000)), ((431111/1000000),(124187/200000)), ((400429/1000000),(765221/1000000)), ((257313/1000000),(124427/250000)), ((29447/31250),1), ((9179/40000),(278797/500000)), ((63137/500000),(309763/1000000)), ((963871/1000000),1)]
def cutGroup1 : List Cut := [⟨4,12,true,(63137/500000)⟩, ⟨5,2,false,(856939/1000000)⟩, ⟨5,11,false,(278797/500000)⟩, ⟨6,4,true,(337943/500000)⟩, ⟨6,5,false,(436571/500000)⟩, ⟨6,12,false,(309763/1000000)⟩, ⟨6,13,true,(963871/1000000)⟩, ⟨7,11,true,(9179/40000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((13679/100000),(89641/500000)), ((48847/250000),(347047/1000000)), ((69183/100000),(856939/1000000)), ((112631/200000),(55/64)), ((337943/500000),(55/64)), ((83079/100000),(436571/500000)), ((150791/1000000),(327317/1000000)), ((227679/500000),(306911/500000)), ((217357/500000),(356029/500000)), ((270081/1000000),(242873/500000)), ((29447/31250),1), ((9179/40000),(278797/500000)), ((63137/500000),(309763/1000000)), ((963871/1000000),1)]
def cutGroup2 : List Cut := [⟨8,6,false,(327317/1000000)⟩, ⟨8,7,false,(306911/500000)⟩, ⟨9,8,true,(217357/500000)⟩, ⟨10,8,false,(356029/500000)⟩, ⟨11,9,false,(242873/500000)⟩, ⟨12,6,true,(150791/1000000)⟩, ⟨13,9,true,(270081/1000000)⟩, ⟨14,7,true,(227679/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((70289/500000),(89641/500000)), ((48847/250000),(84551/250000)), ((714123/1000000),(426179/500000)), ((112631/200000),(55/64)), ((337943/500000),(856939/1000000)), ((83079/100000),(436571/500000)), ((20371/125000),(327317/1000000)), ((227679/500000),(306911/500000)), ((17931/40000),(356029/500000)), ((270081/1000000),(242873/500000)), ((29447/31250),1), ((9179/40000),(534061/1000000)), ((63137/500000),(309763/1000000)), ((963871/1000000),1)]
def cutGroup3 : List Cut := [⟨15,6,true,(20371/125000)⟩, ⟨16,8,true,(17931/40000)⟩, ⟨17,4,false,(856939/1000000)⟩, ⟨18,0,true,(70289/500000)⟩, ⟨18,1,false,(84551/250000)⟩, ⟨18,2,true,(714123/1000000)⟩, ⟨19,2,false,(426179/500000)⟩, ⟨19,11,false,(534061/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((70779/500000),(89641/500000)), ((48847/250000),(333623/1000000)), ((714123/1000000),(426179/500000)), ((112631/200000),(426179/500000)), ((337943/500000),(426179/500000)), ((83079/100000),(217979/250000)), ((20371/125000),(292637/1000000)), ((227679/500000),(306911/500000)), ((17931/40000),(356029/500000)), ((270081/1000000),(242873/500000)), ((29447/31250),1), ((9179/40000),(534061/1000000)), ((31791/250000),(151373/500000)), ((963871/1000000),1)]
def cutGroup4 : List Cut := [⟨20,4,false,(426179/500000)⟩, ⟨21,5,false,(217979/250000)⟩, ⟨21,12,false,(151373/500000)⟩, ⟨22,12,true,(31791/250000)⟩, ⟨23,3,false,(426179/500000)⟩, ⟨24,6,false,(292637/1000000)⟩, ⟨0,0,true,(70779/500000)⟩, ⟨0,1,false,(333623/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((70779/500000),(44479/250000)), ((40021/200000),(333623/1000000)), ((714123/1000000),(170139/200000)), ((582989/1000000),(426179/500000)), ((337943/500000),(426179/500000)), ((417779/500000),(217979/250000)), ((20371/125000),(292637/1000000)), ((227679/500000),(306911/500000)), ((17931/40000),(356029/500000)), ((270081/1000000),(242873/500000)), ((475109/500000),1), ((9179/40000),(131761/250000)), ((63667/500000),(151373/500000)), ((963871/1000000),1)]
def cutGroup5 : List Cut := [⟨1,1,true,(40021/200000)⟩, ⟨1,3,true,(582989/1000000)⟩, ⟨3,0,false,(44479/250000)⟩, ⟨3,5,true,(417779/500000)⟩, ⟨3,10,true,(475109/500000)⟩, ⟨4,12,true,(63667/500000)⟩, ⟨5,2,false,(170139/200000)⟩, ⟨5,11,false,(131761/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((70779/500000),(44479/250000)), ((40021/200000),(333623/1000000)), ((714123/1000000),(170139/200000)), ((582989/1000000),(426179/500000)), ((346441/500000),(426179/500000)), ((417779/500000),(871729/1000000)), ((20371/125000),(292637/1000000)), ((227679/500000),(59541/100000)), ((17931/40000),(88177/125000)), ((270081/1000000),(461001/1000000)), ((475109/500000),1), ((3988/15625),(131761/250000)), ((63667/500000),(28681/100000)), ((969233/1000000),1)]
def cutGroup6 : List Cut := [⟨6,4,true,(346441/500000)⟩, ⟨6,5,false,(871729/1000000)⟩, ⟨6,12,false,(28681/100000)⟩, ⟨6,13,true,(969233/1000000)⟩, ⟨7,11,true,(3988/15625)⟩, ⟨8,7,false,(59541/100000)⟩, ⟨10,8,false,(88177/125000)⟩, ⟨11,9,false,(461001/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((142947/1000000),(44479/250000)), ((40021/200000),(327977/1000000)), ((714123/1000000),(170139/200000)), ((582989/1000000),(426179/500000)), ((346441/500000),(170139/200000)), ((417779/500000),(871729/1000000)), ((33763/200000),(292637/1000000)), ((18587/40000),(59541/100000)), ((228227/500000),(701041/1000000)), ((57103/200000),(461001/1000000)), ((475109/500000),1), ((3988/15625),(131761/250000)), ((63667/500000),(28681/100000)), ((969233/1000000),1)]
def cutGroup7 : List Cut := [⟨13,9,true,(57103/200000)⟩, ⟨25,8,false,(701041/1000000)⟩, ⟨14,7,true,(18587/40000)⟩, ⟨15,6,true,(33763/200000)⟩, ⟨16,8,true,(228227/500000)⟩, ⟨17,4,false,(170139/200000)⟩, ⟨18,0,true,(142947/1000000)⟩, ⟨18,1,false,(327977/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((142947/1000000),(44479/250000)), ((40021/200000),(327977/1000000)), ((722823/1000000),(422127/500000)), ((590757/1000000),(426179/500000)), ((346441/500000),(422127/500000)), ((417779/500000),(870279/1000000)), ((33763/200000),(292637/1000000)), ((18587/40000),(59541/100000)), ((228227/500000),(701041/1000000)), ((57103/200000),(461001/1000000)), ((475109/500000),1), ((3988/15625),(516833/1000000)), ((15983/125000),(139353/500000)), ((969233/1000000),1)]
def cutGroup8 : List Cut := [⟨18,2,true,(722823/1000000)⟩, ⟨19,2,false,(422127/500000)⟩, ⟨19,3,true,(590757/1000000)⟩, ⟨19,11,false,(516833/1000000)⟩, ⟨20,4,false,(422127/500000)⟩, ⟨21,5,false,(870279/1000000)⟩, ⟨21,12,false,(139353/500000)⟩, ⟨22,12,true,(15983/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((18047/125000),(176279/1000000)), ((102089/500000),(5024/15625)), ((722823/1000000),(422127/500000)), ((601047/1000000),(422127/500000)), ((346441/500000),(422127/500000)), ((104797/125000),(870279/1000000)), ((33763/200000),(292637/1000000)), ((18587/40000),(59541/100000)), ((228227/500000),(701041/1000000)), ((57103/200000),(461001/1000000)), ((19121/20000),1), ((3988/15625),(516833/1000000)), ((15983/125000),(139353/500000)), ((969233/1000000),1)]
def cutGroup9 : List Cut := [⟨23,3,false,(422127/500000)⟩, ⟨0,0,true,(18047/125000)⟩, ⟨0,1,false,(5024/15625)⟩, ⟨1,1,true,(102089/500000)⟩, ⟨1,3,true,(601047/1000000)⟩, ⟨3,0,false,(176279/1000000)⟩, ⟨3,5,true,(104797/125000)⟩, ⟨3,10,true,(19121/20000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((18047/125000),(176279/1000000)), ((102089/500000),(5024/15625)), ((722823/1000000),(13158/15625)), ((601047/1000000),(422127/500000)), ((28141/40000),(422127/500000)), ((104797/125000),(870137/1000000)), ((33763/200000),(292637/1000000)), ((18587/40000),(59541/100000)), ((228227/500000),(701041/1000000)), ((57103/200000),(461001/1000000)), ((19121/20000),1), ((4262/15625),(508729/1000000)), ((32029/250000),(53769/200000)), ((486529/500000),1)]
def cutGroup10 : List Cut := [⟨4,12,true,(32029/250000)⟩, ⟨5,2,false,(13158/15625)⟩, ⟨5,11,false,(508729/1000000)⟩, ⟨6,4,true,(28141/40000)⟩, ⟨6,5,false,(870137/1000000)⟩, ⟨6,12,false,(53769/200000)⟩, ⟨6,13,true,(486529/500000)⟩, ⟨7,11,true,(4262/15625)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((18047/125000),(176279/1000000)), ((102089/500000),(5024/15625)), ((722823/1000000),(13158/15625)), ((601047/1000000),(422127/500000)), ((28141/40000),(422127/500000)), ((104797/125000),(870137/1000000)), ((17257/100000),(71381/250000)), ((235321/500000),(146317/250000)), ((228227/500000),(671261/1000000)), ((295981/1000000),(446893/1000000)), ((19121/20000),1), ((4262/15625),(508729/1000000)), ((32029/250000),(53769/200000)), ((486529/500000),1)]
def cutGroup11 : List Cut := [⟨8,6,false,(71381/250000)⟩, ⟨8,7,false,(146317/250000)⟩, ⟨10,8,false,(70067/100000)⟩, ⟨11,9,false,(446893/1000000)⟩, ⟨13,9,true,(295981/1000000)⟩, ⟨25,8,false,(671261/1000000)⟩, ⟨14,7,true,(235321/500000)⟩, ⟨15,6,true,(17257/100000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((145783/1000000),(176279/1000000)), ((102089/500000),(15727/50000)), ((2927/4000),(837267/1000000)), ((619459/1000000),(422127/500000)), ((28141/40000),(13158/15625)), ((104797/125000),(870137/1000000)), ((17257/100000),(71381/250000)), ((235321/500000),(146317/250000)), ((462149/1000000),(671261/1000000)), ((295981/1000000),(446893/1000000)), ((19121/20000),1), ((4262/15625),(497563/1000000)), ((32029/250000),(53769/200000)), ((486529/500000),1)]
def cutGroup12 : List Cut := [⟨16,8,true,(462149/1000000)⟩, ⟨17,4,false,(13158/15625)⟩, ⟨18,0,true,(145783/1000000)⟩, ⟨18,1,false,(15727/50000)⟩, ⟨18,2,true,(2927/4000)⟩, ⟨19,2,false,(837267/1000000)⟩, ⟨19,3,true,(619459/1000000)⟩, ⟨19,11,false,(497563/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨20,4,false,(837267/1000000)⟩, ⟨21,5,false,(434429/500000)⟩, ⟨21,12,false,(130929/500000)⟩, ⟨22,12,true,(128617/1000000)⟩, ⟨23,3,false,(837267/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  exact coordinate_bounds p hbox hs hstate39

end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (9,2,6) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) false, Bracket.fact (2,4,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) false :: Bracket.fact (2,4,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) false hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((-6602191393/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,4,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-142666065963/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-94845726667/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-297368177259/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-153219468171/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-76833835387/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((85994037211/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-1234198221/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-54212426681/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-77459046427/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((9863392297/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-39806247341/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-4297068107/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-1915017803/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-1268895851/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-47650485623/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,1,6) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((-244532555663/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,1,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-138937906123/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (4,6,9) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-243619994033/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (4,7,9) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-314749366737/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (5,6,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-149107265403/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (5,7,8) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-5274746001/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb22 := (Bracket.fact (6,8,9) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-11071623537/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb23 := (Bracket.fact (7,8,9) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    change 0 < sarea (W 9) (W 2) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 2 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,2,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,2,6) false) :: tb23
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,2,6) false hp,ht23⟩
    have hl := p.domain.triangle_checked (t := (2,1,9)) (sg := false) (ps := [6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
          [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((16898292223/62500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb24 := (Bracket.fact (9,2,6) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  have hf24 : SFact.Holds W (Bracket.fact (3,9,7) false) := by
    apply Bracket.fact_intro (3,9,7) false
    change sarea (W 3) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (3,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (3,9,7) true) :: tb24
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,9,7) true hp,ht24⟩
    have hl := p.domain.triangle_checked (t := (2,3,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
          [(1,[2, 13]), (-1,[1, 13])] ((633089/1000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb25 := (Bracket.fact (3,9,7) false) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  exact ht25

def seeds : List Endpoint := [⟨156, false, (4635716301/12500000000)⟩, ⟨389, false, (568346664879/1000000000000)⟩, ⟨358, false, (11291748627/40000000000)⟩, ⟨349, false, (773233357511/1000000000000)⟩, ⟨345, false, (11675274443/40000000000)⟩, ⟨289, false, (833418357843/1000000000000)⟩, ⟨126, false, (47544243143/250000000000)⟩, ⟨249, false, (859086731787/1000000000000)⟩, ⟨124, false, (431203906401/500000000000)⟩, ⟨123, false, (275032221181/500000000000)⟩, ⟨69, false, (40423412941/200000000000)⟩, ⟨18, false, (28923/40000)⟩, ⟨16, false, (2064552663/10000000000)⟩, ⟨15, false, (24216273441/40000000000)⟩, ⟨49, false, (198323553477/250000000000)⟩, ⟨14, false, (28923/40000)⟩, ⟨13, false, (24216273441/40000000000)⟩, ⟨24, false, (4802327069/12500000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (314749366737/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (138937906123/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (117023415829/1000000000000)⟩, ⟨145, true, (6134682331/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨139, true, (93999129693/500000000000)⟩, ⟨138, true, (40995557683/125000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (14144529659/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (655084020161/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (66512628493/500000000000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (77852317559/125000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (153219468171/500000000000)⟩, ⟨124, true, (38475892341/50000000000)⟩, ⟨234, true, (25844448939/100000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨16, true, (11425807929/100000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (77961750537/125000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (662097/1000000)⟩, ⟨45, true, (67574390051/250000000000)⟩, ⟨39, true, (605715509393/1000000000000)⟩, ⟨36, true, (6145514807/25000000000)⟩, ⟨13, true, (1937957919/4000000000)⟩, ⟨35, true, (29070981009/40000000000)⟩, ⟨34, true, (492395413/1000000000)⟩, ⟨29, true, (37071443761/200000000000)⟩, ⟨27, true, (98040594911/1000000000000)⟩, ⟨12, true, (67592820633/500000000000)⟩, ⟨25, true, (276974303701/1000000000000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (4635716301/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((4635716301/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (568346664879/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((568346664879/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (11291748627/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((11291748627/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (773233357511/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((773233357511/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (11675274443/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((11675274443/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (833418357843/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((833418357843/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (47544243143/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((47544243143/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (859086731787/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((859086731787/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (431203906401/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((431203906401/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (275032221181/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((275032221181/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (40423412941/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((40423412941/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (28923/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((28923/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (2064552663/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((2064552663/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (24216273441/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((24216273441/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (198323553477/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((198323553477/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (28923/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((28923/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (24216273441/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((24216273441/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (4802327069/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((4802327069/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (314749366737/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-314749366737/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (138937906123/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-138937906123/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (117023415829/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-117023415829/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (6134682331/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-6134682331/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (93999129693/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-93999129693/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,8) false (40995557683/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-40995557683/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (14144529659/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-14144529659/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (655084020161/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-655084020161/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (66512628493/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-66512628493/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (77852317559/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-77852317559/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,6) true (153219468171/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-153219468171/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (38475892341/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-38475892341/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,4) true (25844448939/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-25844448939/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (11425807929/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-11425807929/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (77961750537/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-77961750537/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (662097/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-662097/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (67574390051/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-67574390051/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (605715509393/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-605715509393/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (6145514807/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-6145514807/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (1937957919/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-1937957919/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (29070981009/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-29070981009/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (492395413/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-492395413/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (37071443761/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-37071443761/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (98040594911/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-98040594911/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,1) true (67592820633/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 1 false
              [(-1,[1, 5]), (1,[0, 1])] ((-67592820633/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,5) true (276974303701/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-276974303701/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [[(1,[24, 347]), (-1,[34, 247]), (-1,[47, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,5,7⟩
def clause : Clause := [[(1,[24, 457]), (-1,[45, 247]), (-1,[47, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,3,6,8⟩
def clause : Clause := [[(1,[123, 168]), (-1,[126, 138]), (-1,[128, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,3,4,5,6⟩
def clause : Clause := [[(-1,[348, 568]), (1,[358, 468]), (-1,[368, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,2,3,6⟩
def clause : Clause := [[(-1,[29, 369]), (-1,[39, 269]), (1,[69, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(1,[126, 49]), (-1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 1 2 3 6 9
def clause : Clause := [[(-1,[236, 19]), (-1,[369, 12]), (-1,[269, 13]), (1,[239, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 1 6 7 8
def clause : Clause := [[(-1,[167, 248]), (-1,[678, 124]), (1,[178, 246]), (-1,[168, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 1 6 8
def clause : Clause := [[(1,[16, 289]), (-1,[168, 29]), (-1,[68, 129]), (-1,[18, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (-1,[247, 39]), (-1,[47, 239]), (1,[27, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 4 6 7 8
def clause : Clause := [[(1,[467, 389]), (-1,[678, 349]), (-1,[478, 369]), (-1,[468, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 7 2 1 6 9
def clause : Clause := [[(1,[126, 479]), (-1,[169, 247]), (-1,[269, 147]), (-1,[129, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 6 3 4 7 9
def clause : Clause := [[(-1,[347, 169]), (-1,[479, 136]), (-1,[379, 146]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [61, 52, 41], ⟨24, true, (7101/25000)⟩⟩, ⟨.polynomial 0, [18, 53, 42], ⟨27, false, (198187/1000000)⟩⟩, ⟨.polynomial 1, [11, 40, 33], ⟨236, false, (72813/200000)⟩⟩, ⟨.polynomial 2, [44, 42, 28], ⟨245, true, (303023/1000000)⟩⟩, ⟨.polynomial 3, [11, 39, 27], ⟨246, false, (488211/1000000)⟩⟩, ⟨.polynomial 4, [59, 54, 58, 55, 18], ⟨46, true, (152721/1000000)⟩⟩, ⟨.polynomial 5, [49, 41, 48, 42, 13], ⟨126, true, (65377/500000)⟩⟩, ⟨.polynomial 6, [63, 36, 62, 38, 23], ⟨369, true, (84691/500000)⟩⟩]
def state0 : List Endpoint := [⟨369, true, (84691/500000)⟩, ⟨126, true, (65377/500000)⟩, ⟨46, true, (152721/1000000)⟩, ⟨246, false, (488211/1000000)⟩, ⟨245, true, (303023/1000000)⟩, ⟨236, false, (72813/200000)⟩, ⟨27, false, (198187/1000000)⟩, ⟨24, true, (7101/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [67, 49, 60, 52, 25], ⟨347, true, (36351/200000)⟩⟩, ⟨.polynomial 8, [8, 35, 62, 5, 17], ⟨45, true, (17697/62500)⟩⟩, ⟨.polynomial 9, [0, 51, 62, 6, 27], ⟨457, true, (28379/200000)⟩⟩, ⟨.polynomial 10, [64, 52, 63, 54, 28], ⟨147, true, (346551/1000000)⟩⟩, ⟨.polynomial 11, [56, 36, 8, 45, 16], ⟨248, true, (35779/200000)⟩⟩, ⟨.polynomial 12, [4, 37, 46, 2, 17], ⟨478, true, (51561/500000)⟩⟩, ⟨.polynomial 13, [57, 45, 7, 48, 23], ⟨146, true, (285821/1000000)⟩⟩, ⟨.polynomial 14, [55, 46, 8, 47, 15], ⟨123, true, (101383/250000)⟩⟩]
def state1 : List Endpoint := [⟨123, true, (101383/250000)⟩, ⟨146, true, (285821/1000000)⟩, ⟨478, true, (51561/500000)⟩, ⟨248, true, (35779/200000)⟩, ⟨147, true, (346551/1000000)⟩, ⟨457, true, (28379/200000)⟩, ⟨45, true, (17697/62500)⟩, ⟨347, true, (36351/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [9, 46, 53, 47, 25], ⟨168, true, (97647/500000)⟩⟩, ⟨.polynomial 16, [49, 36, 48, 39, 17], ⟨139, true, (200673/1000000)⟩⟩, ⟨.polynomial 17, [51, 39, 46, 42, 20], ⟨468, true, (195607/1000000)⟩⟩, ⟨.polynomial 18, [79, 11, 74, 54, 29], ⟨239, true, (108511/250000)⟩⟩, ⟨.polynomial 19, [39, 19, 55, 73, 56, 14, 34], ⟨126, true, (136527/1000000)⟩⟩, ⟨.polynomial 20, [52, 72, 40, 80, 3, 15, 36], ⟨369, true, (46483/250000)⟩⟩, ⟨.polynomial 21, [6, 72, 53, 85, 1, 80, 35], ⟨236, true, (13437/50000)⟩⟩, ⟨.polynomial 22, [1, 86, 58, 81, 3, 73, 20], ⟨59, true, (437983/1000000)⟩⟩]
def state2 : List Endpoint := [⟨59, true, (437983/1000000)⟩, ⟨236, true, (13437/50000)⟩, ⟨369, true, (46483/250000)⟩, ⟨126, true, (136527/1000000)⟩, ⟨239, true, (108511/250000)⟩, ⟨468, true, (195607/1000000)⟩, ⟨139, true, (200673/1000000)⟩, ⟨168, true, (97647/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨59, true, (437983/1000000)⟩, ⟨236, true, (13437/50000)⟩, ⟨468, true, (195607/1000000)⟩, ⟨139, true, (200673/1000000)⟩, ⟨168, true, (97647/500000)⟩, ⟨146, true, (285821/1000000)⟩, ⟨478, true, (51561/500000)⟩, ⟨248, true, (35779/200000)⟩, ⟨147, true, (346551/1000000)⟩, ⟨347, true, (36351/200000)⟩, ⟨246, false, (488211/1000000)⟩, ⟨27, false, (198187/1000000)⟩, ⟨24, true, (7101/25000)⟩, ⟨389, false, (568346664879/1000000000000)⟩, ⟨349, false, (773233357511/1000000000000)⟩, ⟨289, false, (833418357843/1000000000000)⟩, ⟨126, false, (47544243143/250000000000)⟩, ⟨18, false, (28923/40000)⟩, ⟨16, false, (2064552663/10000000000)⟩, ⟨15, false, (24216273441/40000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (66512628493/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (38475892341/50000000000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (605715509393/1000000000000)⟩, ⟨13, true, (1937957919/4000000000)⟩, ⟨35, true, (29070981009/40000000000)⟩, ⟨29, true, (37071443761/200000000000)⟩, ⟨12, true, (67592820633/500000000000)⟩]
theorem retainChecked3 : references state2 [0, 1, 5, 6, 7, 9, 10, 11, 12, 15, 19, 22, 23, 25, 27, 29, 30, 35, 36, 37, 42, 43, 44, 51, 55, 59, 60, 65, 67, 69, 70, 71, 72, 74, 76, 79, 81, 82, 84, 86] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [24, 0, 21, 37, 3, 33, 19], ⟨369, true, (209751/1000000)⟩⟩, ⟨.polynomial 24, [2, 32, 0, 40, 26, 37, 19], ⟨239, true, (119161/250000)⟩⟩, ⟨.polynomial 25, [24, 9, 22, 30, 6, 29, 12], ⟨178, true, (108933/500000)⟩⟩, ⟨.polynomial 26, [7, 41, 33, 29, 35, 28, 18], ⟨16, true, (165409/1000000)⟩⟩, ⟨.polynomial 27, [16, 27, 31, 39, 38, 2, 15], ⟨349, true, (160297/250000)⟩⟩, ⟨.polynomial 28, [25, 40, 34, 4, 35, 28, 18], ⟨67, true, (17909/100000)⟩⟩, ⟨.polynomial 29, [26, 1, 12, 5, 8, 29, 19], ⟨467, true, (21873/125000)⟩⟩, ⟨.polynomial 30, [28, 34, 32, 15, 33, 0, 23], ⟨479, true, (168673/500000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (168673/500000)⟩, ⟨467, true, (21873/125000)⟩, ⟨67, true, (17909/100000)⟩, ⟨349, true, (160297/250000)⟩, ⟨16, true, (165409/1000000)⟩, ⟨178, true, (108933/500000)⟩, ⟨239, true, (119161/250000)⟩, ⟨369, true, (209751/1000000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨479, true, (168673/500000)⟩, ⟨67, true, (17909/100000)⟩, ⟨16, true, (165409/1000000)⟩, ⟨178, true, (108933/500000)⟩, ⟨146, true, (285821/1000000)⟩, ⟨347, true, (36351/200000)⟩, ⟨349, false, (773233357511/1000000000000)⟩, ⟨18, false, (28923/40000)⟩, ⟨169, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 2, 4, 5, 13, 17, 22, 25, 29, 31, 32, 37] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [5, 8, 0, 10, 9, 4, 6], ⟨167, true, (96811/1000000)⟩⟩, ⟨.polynomial 32, [3, 2, 0], ⟨17, true, (44131/100000)⟩⟩, ⟨.polynomial 33, [9, 13, 5], ⟨17, false, (412209/1000000)⟩⟩]
def state4 : List Endpoint := [⟨17, false, (412209/1000000)⟩, ⟨17, true, (44131/100000)⟩, ⟨167, true, (96811/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  exact false_of_endpoints (index := areaIndex (0,1,7))
    (l := 1) (u := 0) (low := (44131/100000)) (high := (412209/1000000))
    hstate4 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds false (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7))) : False := by
  have hbox := Stage0.phaseOne_box p hc hAFP hAEQ hAPS hAQR hBEQ
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hAQR hBEQ
  exact Stage2.excluded p hc hbox hAFP hAEQ hAPS hAQR hBEQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmpmp
