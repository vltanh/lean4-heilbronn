module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the BC/SH route rmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppp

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,4) true, Bracket.fact (3,7,5) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (4,7,9) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb21 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,5,8) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: tb16
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht16 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb22 := (Bracket.fact (2,9,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨247, false, (48400/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (48400/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((48400/63001))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(1,[126, 49]), (-1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (-1,[156, 34]), (-1,[136, 45]), (1,[356, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 6 9 0 2 3 1
def clause : Clause := [[(-1,[23, 169]), (1,[123, 69]), (-1,[13, 269]), (-1,[12, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 7 9 3 4 1 6
def clause : Clause := [[(-1,[134, 679]), (1,[146, 379]), (-1,[136, 479]), (-1,[346, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.supportPent (9,6,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 7 0 3 4 6
def clause : Clause := [[(-1,[34, 267]), (-1,[346, 27]), (-1,[46, 237]), (1,[36, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 1 4 6 7 9
def clause : Clause := [[(-1,[467, 159]), (-1,[679, 145]), (1,[479, 156]), (-1,[469, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(-1,[145, 679]), (1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨0,3,4,6,9⟩
def clause : Clause := [[(-1,[34, 69]), (1,[36, 49]), (-1,[39, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,2,0,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    signed_clause hs C42.terms (by
      have h := p.upper_area.1
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 52, 47], ⟨146, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [58, 32, 56, 36, 17], ⟨346, true, (23801/250000)⟩⟩, ⟨.polynomial 2, [46, 36, 44, 37, 5], ⟨234, true, (11851/125000)⟩⟩, ⟨.polynomial 3, [38, 26, 35, 30, 4], ⟨137, true, (137151/1000000)⟩⟩, ⟨.polynomial 4, [39, 23, 35, 30, 6], ⟨146, true, (3269/15625)⟩⟩, ⟨.polynomial 5, [24, 66, 42, 58, 44, 57, 18], ⟨126, true, (47313/500000)⟩⟩, ⟨.polynomial 6, [38, 58, 30, 63, 37, 60, 20], ⟨356, true, (4499/25000)⟩⟩, ⟨.polynomial 7, [38, 58, 26, 64, 37, 59, 21], ⟨369, true, (161999/1000000)⟩⟩]
def state0 : List Endpoint := [⟨369, true, (161999/1000000)⟩, ⟨356, true, (4499/25000)⟩, ⟨126, true, (47313/500000)⟩, ⟨146, true, (3269/15625)⟩, ⟨137, true, (137151/1000000)⟩, ⟨234, true, (11851/125000)⟩, ⟨346, true, (23801/250000)⟩, ⟨146, false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 39, 60, 52, 66, 43, 24], ⟨246, true, (121759/1000000)⟩⟩, ⟨.polynomial 9, [63, 40, 58, 44, 61, 41, 25], ⟨456, true, (39731/250000)⟩⟩, ⟨.polynomial 10, [1, 6, 48, 45, 51, 41, 19], ⟨467, true, (62211/500000)⟩⟩, ⟨.polynomial 11, [2, 41, 48, 46, 51, 42, 20], ⟨469, true, (150591/1000000)⟩⟩, ⟨.polynomial 12, [74, 31, 68, 49, 71, 4, 21], ⟨69, true, (6341/62500)⟩⟩, ⟨.polynomial 13, [48, 30, 44, 38, 11, 31, 12], ⟨379, true, (25121/250000)⟩⟩, ⟨.polynomial 14, [66, 63, 4], ⟨45, true, (86231/250000)⟩⟩, ⟨.polynomial 15, [67, 62, 10], ⟨14, true, (24701/62500)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (24701/62500)⟩, ⟨45, true, (86231/250000)⟩, ⟨379, true, (25121/250000)⟩, ⟨69, true, (6341/62500)⟩, ⟨469, true, (150591/1000000)⟩, ⟨467, true, (62211/500000)⟩, ⟨456, true, (39731/250000)⟩, ⟨246, true, (121759/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68, 3, 4], ⟨49, true, (345047/1000000)⟩⟩, ⟨.polynomial 17, [60, 25, 9], ⟨269, false, (49799/100000)⟩⟩, ⟨.polynomial 17, [61, 55, 10], ⟨239, true, (347999/1000000)⟩⟩, ⟨.polynomial 18, [10, 57, 8], ⟨247, true, (339181/1000000)⟩⟩, ⟨.polynomial 19, [11, 57, 8], ⟨249, true, (7307/20000)⟩⟩, ⟨.polynomial 20, [17, 7, 39], ⟨139, true, (66127/200000)⟩⟩, ⟨.polynomial 21, [41, 4], ⟨129, true, (8949/62500)⟩⟩, ⟨.polynomial 22, [42, 34], ⟨69, true, (80399/500000)⟩⟩]
def state2 : List Endpoint := [⟨69, true, (80399/500000)⟩, ⟨129, true, (8949/62500)⟩, ⟨139, true, (66127/200000)⟩, ⟨249, true, (7307/20000)⟩, ⟨247, true, (339181/1000000)⟩, ⟨239, true, (347999/1000000)⟩, ⟨269, false, (49799/100000)⟩, ⟨49, true, (345047/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [40, 55, 71, 79, 9, 60, 53], ⟨456, true, (176617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [41, 56, 72, 80, 8, 58, 51], ⟨469, true, (212083/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,1, true⟩, [41, 1, 75, 78, 38, 27], ⟨156, false, (279829/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [41, 22, 74, 79, 84, 62], ⟨346, true, (122219/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [42, 23, 75, 80, 39, 28], ⟨169, false, (46499/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [42, 3, 5, 81, 91, 26, 10], ⟨236, true, (76/625)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,1, true⟩, [43, 4, 6, 82, 44, 56], ⟨146, false, (98877/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [43, 54, 77, 79, 88, 67, 66], ⟨347, true, (5747/31250)⟩⟩]
def state3 : List Endpoint := [⟨347, true, (5747/31250)⟩, ⟨146, false, (98877/200000)⟩, ⟨236, true, (76/625)⟩, ⟨169, false, (46499/100000)⟩, ⟨346, true, (122219/1000000)⟩, ⟨156, false, (279829/500000)⟩, ⟨469, true, (212083/1000000)⟩, ⟨456, true, (176617/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [41, 63, 26, 2, 12, 0, 59], ⟨467, true, (140723/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [42, 64, 27, 3, 12, 66, 59], ⟨469, true, (219543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [39, 1, 72, 25, 93, 18, 80], ⟨16, true, (8099/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [37, 53, 21, 31, 71, 64, 63], ⟨457, true, (62099/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [37, 59, 63, 0, 97, 96, 95], ⟨27, true, (114867/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [38, 60, 64, 1, 21, 87], ⟨17, true, (13617/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [39, 61, 65, 2, 45, 44], ⟨247, false, (352371/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [40, 62, 66, 3, 75, 43], ⟨357, false, (573299/1000000)⟩⟩]
def state4 : List Endpoint := [⟨357, false, (573299/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨17, true, (13617/125000)⟩, ⟨27, true, (114867/1000000)⟩, ⟨457, true, (62099/500000)⟩, ⟨16, true, (8099/62500)⟩, ⟨469, true, (219543/1000000)⟩, ⟨467, true, (140723/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨357, false, (573299/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨17, true, (13617/125000)⟩, ⟨27, true, (114867/1000000)⟩, ⟨457, true, (62099/500000)⟩, ⟨16, true, (8099/62500)⟩, ⟨469, true, (219543/1000000)⟩, ⟨467, true, (140723/1000000)⟩, ⟨146, false, (98877/200000)⟩, ⟨236, true, (76/625)⟩, ⟨169, false, (46499/100000)⟩, ⟨346, true, (122219/1000000)⟩, ⟨156, false, (279829/500000)⟩, ⟨456, true, (176617/1000000)⟩, ⟨69, true, (80399/500000)⟩, ⟨129, true, (8949/62500)⟩, ⟨139, true, (66127/200000)⟩, ⟨356, true, (4499/25000)⟩, ⟨126, true, (47313/500000)⟩, ⟨146, true, (3269/15625)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 33, 34, 35, 36, 40, 41, 42, 46, 48, 49, 50, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 82, 85, 88, 89, 92, 97, 98, 99, 101, 102] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [22, 38, 40, 4, 11, 17, 43], ⟨367, true, (111771/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [11, 33, 34, 36, 47, 12, 45], ⟨347, true, (192789/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 34, 35, 37, 44, 15, 43], ⟨457, true, (36731/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, false⟩, [13, 35, 36, 38, 42, 9], ⟨479, true, (9971/100000)⟩⟩, ⟨.polynomial 23, [58, 57, 17], ⟨45, true, (362617/1000000)⟩⟩, ⟨.polynomial 0, [59, 10, 24], ⟨14, true, (2159/5000)⟩⟩, ⟨.polynomial 24, [60, 20, 12], ⟨49, true, (473341/1000000)⟩⟩, ⟨.polynomial 25, [59, 9, 45], ⟨15, true, (36867/125000)⟩⟩]
def state5 : List Endpoint := [⟨15, true, (36867/125000)⟩, ⟨49, true, (473341/1000000)⟩, ⟨14, true, (2159/5000)⟩, ⟨45, true, (362617/1000000)⟩, ⟨479, true, (9971/100000)⟩, ⟨457, true, (36731/250000)⟩, ⟨347, true, (192789/1000000)⟩, ⟨367, true, (111771/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 26, [17, 26, 51], ⟨123, true, (154613/500000)⟩⟩, ⟨.polynomial 27, [18, 58, 8], ⟨237, true, (326371/1000000)⟩⟩, ⟨.polynomial 28, [7, 50, 48], ⟨145, true, (83231/250000)⟩⟩, ⟨.polynomial 29, [51, 7, 44], ⟨149, true, (28571/100000)⟩⟩, ⟨.polynomial 30, [6, 50, 4, 52, 34], ⟨17, true, (58711/500000)⟩⟩, ⟨.polynomial 4, [59, 47, 56, 1, 36], ⟨146, true, (210121/1000000)⟩⟩, ⟨.polynomial 5, [48, 72, 62, 8, 29, 68, 43], ⟨126, true, (117117/1000000)⟩⟩, ⟨.polynomial 7, [58, 8, 49, 70, 31, 69, 45], ⟨369, true, (192379/1000000)⟩⟩]
def state6 : List Endpoint := [⟨369, true, (192379/1000000)⟩, ⟨126, true, (117117/1000000)⟩, ⟨146, true, (210121/1000000)⟩, ⟨17, true, (58711/500000)⟩, ⟨149, true, (28571/100000)⟩, ⟨145, true, (83231/250000)⟩, ⟨237, true, (326371/1000000)⟩, ⟨123, true, (154613/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 31, [71, 65, 27, 19, 70, 6, 17], ⟨36, true, (96141/1000000)⟩⟩, ⟨.polynomial 8, [75, 60, 71, 8, 73, 63, 48], ⟨246, true, (126019/1000000)⟩⟩, ⟨.polynomial 32, [25, 55, 50, 7, 24, 56, 30], ⟨479, true, (115189/1000000)⟩⟩, ⟨.polynomial 13, [65, 51, 62, 0, 30, 52, 27], ⟨379, true, (124497/1000000)⟩⟩, ⟨.polynomial 33, [9, 52, 6, 56, 33, 53, 32], ⟨479, true, (29897/250000)⟩⟩, ⟨.polynomial 34, [4, 35, 5], ⟨39, true, (224659/500000)⟩⟩, ⟨.polynomial 15, [76, 27, 8], ⟨14, true, (86541/200000)⟩⟩, ⟨.polynomial 35, [75, 10, 61], ⟨15, true, (151711/500000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (151711/500000)⟩, ⟨14, true, (86541/200000)⟩, ⟨39, true, (224659/500000)⟩, ⟨479, true, (29897/250000)⟩, ⟨379, true, (124497/1000000)⟩, ⟨479, true, (115189/1000000)⟩, ⟨246, true, (126019/1000000)⟩, ⟨36, true, (96141/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 17, [33, 49, 8], ⟨269, false, (43901/100000)⟩⟩, ⟨.polynomial 17, [34, 73, 9], ⟨239, true, (406979/1000000)⟩⟩, ⟨.polynomial 18, [8, 75, 33], ⟨247, true, (179871/500000)⟩⟩, ⟨.polynomial 19, [9, 75, 33], ⟨249, true, (219281/500000)⟩⟩, ⟨.polynomial 20, [48, 8, 61], ⟨139, true, (44331/125000)⟩⟩, ⟨.polynomial 36, [69, 8, 62], ⟨149, true, (76397/250000)⟩⟩, ⟨.polynomial 21, [64, 5], ⟨129, true, (15927/100000)⟩⟩, ⟨.polynomial 37, [21, 32], ⟨234, true, (50767/500000)⟩⟩]
def state8 : List Endpoint := [⟨234, true, (50767/500000)⟩, ⟨129, true, (15927/100000)⟩, ⟨149, true, (76397/250000)⟩, ⟨139, true, (44331/125000)⟩, ⟨249, true, (219281/500000)⟩, ⟨247, true, (179871/500000)⟩, ⟨239, true, (406979/1000000)⟩, ⟨269, false, (43901/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [63, 75, 37, 15, 27, 79, 21], ⟨456, true, (37541/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [64, 76, 38, 16, 26, 77, 3], ⟨469, true, (234539/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [64, 20, 39, 88, 89, 80], ⟨346, true, (122521/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [65, 21, 40, 89, 63, 56], ⟨169, false, (464819/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [65, 2, 50, 90, 91, 14], ⟨36, true, (97913/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [66, 3, 51, 91, 96, 5, 11], ⟨236, true, (8089/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,1, true⟩, [67, 4, 52, 92, 68, 8], ⟨146, false, (491439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [65, 82, 24, 1, 12, 37, 79], ⟨467, true, (74147/500000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (74147/500000)⟩, ⟨146, false, (491439/1000000)⟩, ⟨236, true, (8089/62500)⟩, ⟨36, true, (97913/1000000)⟩, ⟨169, false, (464819/1000000)⟩, ⟨346, true, (122521/1000000)⟩, ⟨469, true, (234539/1000000)⟩, ⟨456, true, (37541/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨467, true, (74147/500000)⟩, ⟨146, false, (491439/1000000)⟩, ⟨236, true, (8089/62500)⟩, ⟨36, true, (97913/1000000)⟩, ⟨169, false, (464819/1000000)⟩, ⟨346, true, (122521/1000000)⟩, ⟨456, true, (37541/200000)⟩, ⟨129, true, (15927/100000)⟩, ⟨149, true, (76397/250000)⟩, ⟨139, true, (44331/125000)⟩, ⟨249, true, (219281/500000)⟩, ⟨15, true, (151711/500000)⟩, ⟨14, true, (86541/200000)⟩, ⟨479, true, (29897/250000)⟩, ⟨246, true, (126019/1000000)⟩, ⟨369, true, (192379/1000000)⟩, ⟨126, true, (117117/1000000)⟩, ⟨146, true, (210121/1000000)⟩, ⟨17, true, (58711/500000)⟩, ⟨145, true, (83231/250000)⟩, ⟨457, true, (36731/250000)⟩, ⟨357, false, (573299/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨156, false, (279829/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 16, 17, 19, 22, 24, 25, 26, 27, 29, 37, 40, 41, 52, 54, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [31, 46, 16, 2, 10, 47, 8], ⟨469, true, (236331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [23, 1, 53, 15, 61, 13, 19], ⟨16, true, (28439/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [29, 45, 46, 22, 14, 13], ⟨17, true, (5947/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [29, 41, 16, 47, 8, 49, 18], ⟨367, true, (113827/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [8, 41, 42, 44, 53, 9, 51], ⟨347, true, (48249/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 42, 43, 45, 24, 11, 50], ⟨457, true, (159951/1000000)⟩⟩, ⟨.polynomial 38, [9, 30, 21], ⟨39, true, (45109/100000)⟩⟩, ⟨.polynomial 23, [64, 63, 13], ⟨45, true, (74741/200000)⟩⟩]
def state10 : List Endpoint := [⟨45, true, (74741/200000)⟩, ⟨39, true, (45109/100000)⟩, ⟨457, true, (159951/1000000)⟩, ⟨347, true, (48249/250000)⟩, ⟨367, true, (113827/1000000)⟩, ⟨17, true, (5947/50000)⟩, ⟨16, true, (28439/200000)⟩, ⟨469, true, (236331/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 0, [65, 6, 25], ⟨14, true, (111329/250000)⟩⟩, ⟨.polynomial 24, [66, 33, 8], ⟨49, true, (490129/1000000)⟩⟩, ⟨.polynomial 25, [65, 7, 53], ⟨15, true, (15247/50000)⟩⟩, ⟨.polynomial 26, [13, 27, 57], ⟨123, true, (339541/1000000)⟩⟩, ⟨.polynomial 27, [14, 64, 8], ⟨237, true, (336251/1000000)⟩⟩, ⟨.polynomial 28, [7, 57, 56], ⟨145, true, (345951/1000000)⟩⟩, ⟨.polynomial 39, [72, 38, 7, 71, 48], ⟨36, true, (9811/100000)⟩⟩, ⟨.polynomial 30, [6, 58, 4, 59, 42], ⟨17, true, (121223/1000000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (121223/1000000)⟩, ⟨36, true, (9811/100000)⟩, ⟨145, true, (345951/1000000)⟩, ⟨237, true, (336251/1000000)⟩, ⟨123, true, (339541/1000000)⟩, ⟨15, true, (15247/50000)⟩, ⟨49, true, (490129/1000000)⟩, ⟨14, true, (111329/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 4, [65, 55, 62, 24, 44], ⟨146, true, (133/625)⟩⟩, ⟨.polynomial 5, [56, 78, 68, 8, 24, 74, 51], ⟨126, true, (120397/1000000)⟩⟩, ⟨.polynomial 7, [64, 8, 57, 76, 27, 75, 53], ⟨369, true, (197419/1000000)⟩⟩, ⟨.polynomial 8, [80, 65, 76, 7, 78, 68, 55], ⟨246, true, (13029/100000)⟩⟩, ⟨.polynomial 32, [20, 62, 57, 6, 19, 63, 43], ⟨479, true, (121401/1000000)⟩⟩, ⟨.polynomial 13, [70, 58, 67, 0, 26, 59, 22], ⟨379, true, (31619/250000)⟩⟩, ⟨.polynomial 33, [8, 59, 5, 63, 28, 60, 45], ⟨479, true, (3101/25000)⟩⟩, ⟨.polynomial 15, [80, 21, 6], ⟨14, true, (89599/200000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (89599/200000)⟩, ⟨479, true, (3101/25000)⟩, ⟨379, true, (31619/250000)⟩, ⟨479, true, (121401/1000000)⟩, ⟨246, true, (13029/100000)⟩, ⟨369, true, (197419/1000000)⟩, ⟨126, true, (120397/1000000)⟩, ⟨146, true, (133/625)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [79, 8, 67], ⟨15, true, (307223/1000000)⟩⟩, ⟨.polynomial 17, [27, 55, 6], ⟨269, false, (213073/500000)⟩⟩, ⟨.polynomial 17, [28, 77, 7], ⟨239, true, (419843/1000000)⟩⟩, ⟨.polynomial 18, [7, 79, 27], ⟨247, true, (5806/15625)⟩⟩, ⟨.polynomial 19, [8, 79, 27], ⟨249, true, (459621/1000000)⟩⟩, ⟨.polynomial 20, [54, 7, 67], ⟨139, true, (356627/1000000)⟩⟩, ⟨.polynomial 36, [74, 7, 68], ⟨149, true, (7751/25000)⟩⟩, ⟨.polynomial 21, [70, 5], ⟨129, true, (81389/500000)⟩⟩]
def state13 : List Endpoint := [⟨129, true, (81389/500000)⟩, ⟨149, true, (7751/25000)⟩, ⟨139, true, (356627/1000000)⟩, ⟨249, true, (459621/1000000)⟩, ⟨247, true, (5806/15625)⟩, ⟨239, true, (419843/1000000)⟩, ⟨269, false, (213073/500000)⟩, ⟨15, true, (307223/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [19, 54], ⟨234, true, (3269/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [69, 79, 31, 18, 25, 83, 19], ⟨456, true, (191829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [70, 80, 32, 19, 24, 81, 3], ⟨469, true, (118981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [70, 18, 33, 92, 93, 84], ⟨346, true, (24683/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [71, 19, 34, 93, 69, 62], ⟨169, false, (232157/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [71, 2, 61, 94, 99, 4, 10], ⟨236, true, (65719/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,1, true⟩, [72, 3, 62, 95, 73, 7], ⟨146, false, (98189/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [70, 85, 21, 1, 11, 34, 83], ⟨467, true, (150497/1000000)⟩⟩]
def state14 : List Endpoint := [⟨467, true, (150497/1000000)⟩, ⟨146, false, (98189/200000)⟩, ⟨236, true, (65719/500000)⟩, ⟨169, false, (232157/500000)⟩, ⟨346, true, (24683/200000)⟩, ⟨469, true, (118981/500000)⟩, ⟨456, true, (191829/1000000)⟩, ⟨234, true, (3269/31250)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨467, true, (150497/1000000)⟩, ⟨146, false, (98189/200000)⟩, ⟨236, true, (65719/500000)⟩, ⟨169, false, (232157/500000)⟩, ⟨346, true, (24683/200000)⟩, ⟨456, true, (191829/1000000)⟩, ⟨234, true, (3269/31250)⟩, ⟨129, true, (81389/500000)⟩, ⟨149, true, (7751/25000)⟩, ⟨139, true, (356627/1000000)⟩, ⟨249, true, (459621/1000000)⟩, ⟨15, true, (307223/1000000)⟩, ⟨14, true, (89599/200000)⟩, ⟨479, true, (3101/25000)⟩, ⟨246, true, (13029/100000)⟩, ⟨369, true, (197419/1000000)⟩, ⟨126, true, (120397/1000000)⟩, ⟨146, true, (133/625)⟩, ⟨17, true, (121223/1000000)⟩, ⟨145, true, (345951/1000000)⟩, ⟨457, true, (159951/1000000)⟩, ⟨357, false, (573299/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨156, false, (279829/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 15, 16, 17, 20, 21, 22, 23, 24, 26, 34, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [31, 46, 16, 2, 10, 47, 8], ⟨469, true, (24059/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [23, 1, 53, 15, 61, 13, 19], ⟨16, true, (18133/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [29, 45, 46, 22, 14, 13], ⟨17, true, (15253/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [29, 41, 16, 47, 7, 49, 18], ⟨367, true, (22957/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [7, 41, 42, 44, 53, 8, 51], ⟨347, true, (193609/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 42, 43, 45, 24, 10, 50], ⟨457, true, (163459/1000000)⟩⟩, ⟨.polynomial 23, [63, 62, 11], ⟨45, true, (377829/1000000)⟩⟩, ⟨.polynomial 0, [64, 5, 24], ⟨14, true, (28179/62500)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (28179/62500)⟩, ⟨45, true, (377829/1000000)⟩, ⟨457, true, (163459/1000000)⟩, ⟨347, true, (193609/1000000)⟩, ⟨367, true, (22957/200000)⟩, ⟨17, true, (15253/125000)⟩, ⟨16, true, (18133/125000)⟩, ⟨469, true, (24059/100000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [65, 32, 7], ⟨49, true, (123597/250000)⟩⟩, ⟨.polynomial 25, [64, 6, 52], ⟨15, true, (38503/125000)⟩⟩, ⟨.polynomial 26, [12, 26, 56], ⟨123, true, (68967/200000)⟩⟩, ⟨.polynomial 27, [13, 63, 7], ⟨237, true, (339223/1000000)⟩⟩, ⟨.polynomial 28, [6, 56, 55], ⟨145, true, (349459/1000000)⟩⟩, ⟨.polynomial 30, [5, 56, 3, 57, 40], ⟨17, true, (122617/1000000)⟩⟩, ⟨.polynomial 4, [63, 53, 60, 22, 42], ⟨146, true, (1067/5000)⟩⟩, ⟨.polynomial 5, [54, 76, 66, 7, 22, 72, 49], ⟨126, true, (121401/1000000)⟩⟩]
def state16 : List Endpoint := [⟨126, true, (121401/1000000)⟩, ⟨146, true, (1067/5000)⟩, ⟨17, true, (122617/1000000)⟩, ⟨145, true, (349459/1000000)⟩, ⟨237, true, (339223/1000000)⟩, ⟨123, true, (68967/200000)⟩, ⟨15, true, (38503/125000)⟩, ⟨49, true, (123597/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 7, [62, 7, 55, 74, 25, 73, 51], ⟨369, true, (198189/1000000)⟩⟩, ⟨.polynomial 40, [23, 15, 66, 76, 6, 74, 46], ⟨36, true, (49467/500000)⟩⟩, ⟨.polynomial 8, [79, 64, 75, 7, 77, 67, 54], ⟨246, true, (32759/250000)⟩⟩, ⟨.polynomial 13, [68, 56, 65, 32, 23, 57, 20], ⟨379, true, (127273/1000000)⟩⟩, ⟨.polynomial 33, [7, 57, 5, 61, 25, 58, 43], ⟨479, true, (3919/31250)⟩⟩, ⟨.polynomial 15, [78, 19, 6], ⟨14, true, (56433/125000)⟩⟩, ⟨.polynomial 35, [77, 8, 65], ⟨15, true, (308617/1000000)⟩⟩, ⟨.polynomial 17, [25, 53, 6], ⟨269, false, (211681/500000)⟩⟩]
def state17 : List Endpoint := [⟨269, false, (211681/500000)⟩, ⟨15, true, (308617/1000000)⟩, ⟨14, true, (56433/125000)⟩, ⟨479, true, (3919/31250)⟩, ⟨379, true, (127273/1000000)⟩, ⟨246, true, (32759/250000)⟩, ⟨36, true, (49467/500000)⟩, ⟨369, true, (198189/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 17, [26, 75, 7], ⟨239, true, (422627/1000000)⟩⟩, ⟨.polynomial 18, [6, 77, 25], ⟨247, true, (374533/1000000)⟩⟩, ⟨.polynomial 19, [7, 77, 25], ⟨249, true, (232313/500000)⟩⟩, ⟨.polynomial 20, [52, 7, 65], ⟨139, true, (22339/62500)⟩⟩, ⟨.polynomial 36, [72, 7, 66], ⟨149, true, (19463/62500)⟩⟩, ⟨.polynomial 21, [68, 5], ⟨129, true, (163537/1000000)⟩⟩, ⟨.polynomial 37, [18, 52], ⟨234, true, (105533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [67, 77, 29, 13, 24, 81, 18], ⟨456, true, (193213/1000000)⟩⟩]
def state18 : List Endpoint := [⟨456, true, (193213/1000000)⟩, ⟨234, true, (105533/1000000)⟩, ⟨129, true, (163537/1000000)⟩, ⟨149, true, (19463/62500)⟩, ⟨139, true, (22339/62500)⟩, ⟨249, true, (232313/500000)⟩, ⟨247, true, (374533/1000000)⟩, ⟨239, true, (422627/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨456, true, (193213/1000000)⟩, ⟨234, true, (105533/1000000)⟩, ⟨129, true, (163537/1000000)⟩, ⟨149, true, (19463/62500)⟩, ⟨139, true, (22339/62500)⟩, ⟨249, true, (232313/500000)⟩, ⟨247, true, (374533/1000000)⟩, ⟨239, true, (422627/1000000)⟩, ⟨15, true, (308617/1000000)⟩, ⟨14, true, (56433/125000)⟩, ⟨479, true, (3919/31250)⟩, ⟨246, true, (32759/250000)⟩, ⟨369, true, (198189/1000000)⟩, ⟨126, true, (121401/1000000)⟩, ⟨146, true, (1067/5000)⟩, ⟨17, true, (122617/1000000)⟩, ⟨145, true, (349459/1000000)⟩, ⟨457, true, (163459/1000000)⟩, ⟨347, true, (193609/1000000)⟩, ⟨16, true, (18133/125000)⟩, ⟨469, true, (24059/100000)⟩, ⟨357, false, (573299/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨156, false, (279829/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 16, 17, 18, 19, 26, 27, 30, 31, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [35, 14, 19, 57, 58, 49], ⟨346, true, (24723/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [36, 15, 20, 58, 34, 27], ⟨169, false, (2321/5000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [36, 22, 26, 59, 64, 3, 9], ⟨236, true, (32981/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,1, true⟩, [37, 23, 27, 60, 38, 6], ⟨146, false, (245397/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [35, 50, 17, 1, 10, 22, 48], ⟨467, true, (151177/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [36, 51, 18, 2, 10, 52, 8], ⟨469, true, (24167/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [28, 1, 58, 17, 66, 15, 21], ⟨16, true, (14581/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [34, 50, 51, 24, 16, 15], ⟨17, true, (12281/100000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (12281/100000)⟩, ⟨16, true, (14581/100000)⟩, ⟨469, true, (24167/100000)⟩, ⟨467, true, (151177/1000000)⟩, ⟨146, false, (245397/500000)⟩, ⟨236, true, (32981/250000)⟩, ⟨169, false, (2321/5000)⟩, ⟨346, true, (24723/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [34, 46, 18, 52, 7, 54, 20], ⟨367, true, (57471/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [7, 46, 47, 49, 58, 8, 56], ⟨347, true, (96873/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 47, 48, 50, 26, 10, 55], ⟨457, true, (164457/1000000)⟩⟩, ⟨.polynomial 23, [68, 67, 11], ⟨45, true, (379213/1000000)⟩⟩, ⟨.polynomial 0, [69, 5, 26], ⟨14, true, (45221/100000)⟩⟩, ⟨.polynomial 24, [70, 37, 7], ⟨49, true, (123867/250000)⟩⟩, ⟨.polynomial 25, [69, 6, 57], ⟨15, true, (30881/100000)⟩⟩, ⟨.polynomial 26, [12, 28, 61], ⟨123, true, (13853/40000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (13853/40000)⟩, ⟨15, true, (30881/100000)⟩, ⟨49, true, (123867/250000)⟩, ⟨14, true, (45221/100000)⟩, ⟨45, true, (379213/1000000)⟩, ⟨457, true, (164457/1000000)⟩, ⟨347, true, (96873/500000)⟩, ⟨367, true, (57471/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 27, [13, 68, 7], ⟨237, true, (169933/500000)⟩⟩, ⟨.polynomial 28, [6, 61, 60], ⟨145, true, (350457/1000000)⟩⟩, ⟨.polynomial 30, [5, 61, 3, 62, 45], ⟨17, true, (61481/500000)⟩⟩, ⟨.polynomial 4, [68, 58, 65, 22, 47], ⟨146, true, (13349/62500)⟩⟩, ⟨.polynomial 5, [59, 81, 71, 7, 22, 77, 54], ⟨126, true, (60817/500000)⟩⟩, ⟨.polynomial 7, [67, 7, 60, 79, 25, 78, 56], ⟨369, true, (198421/1000000)⟩⟩, ⟨.polynomial 40, [23, 15, 71, 81, 6, 79, 51], ⟨36, true, (19867/200000)⟩⟩, ⟨.polynomial 8, [84, 69, 80, 7, 82, 72, 59], ⟨246, true, (65623/500000)⟩⟩]
def state21 : List Endpoint := [⟨246, true, (65623/500000)⟩, ⟨36, true, (19867/200000)⟩, ⟨369, true, (198421/1000000)⟩, ⟨126, true, (60817/500000)⟩, ⟨146, true, (13349/62500)⟩, ⟨17, true, (61481/500000)⟩, ⟨145, true, (350457/1000000)⟩, ⟨237, true, (169933/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 13, [73, 61, 70, 34, 23, 62, 20], ⟨379, true, (127609/1000000)⟩⟩, ⟨.polynomial 33, [7, 62, 5, 66, 25, 63, 48], ⟨479, true, (25167/200000)⟩⟩, ⟨.polynomial 15, [83, 19, 6], ⟨14, true, (226197/500000)⟩⟩, ⟨.polynomial 35, [82, 8, 70], ⟨15, true, (154481/500000)⟩⟩, ⟨.polynomial 17, [25, 58, 6], ⟨269, false, (105661/250000)⟩⟩, ⟨.polynomial 17, [26, 80, 7], ⟨239, true, (84669/200000)⟩⟩, ⟨.polynomial 18, [6, 82, 25], ⟨247, true, (375423/1000000)⟩⟩, ⟨.polynomial 19, [7, 82, 25], ⟨249, true, (116479/250000)⟩⟩]
def state22 : List Endpoint := [⟨249, true, (116479/250000)⟩, ⟨247, true, (375423/1000000)⟩, ⟨239, true, (84669/200000)⟩, ⟨269, false, (105661/250000)⟩, ⟨15, true, (154481/500000)⟩, ⟨14, true, (226197/500000)⟩, ⟨479, true, (25167/200000)⟩, ⟨379, true, (127609/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨249, true, (116479/250000)⟩, ⟨247, true, (375423/1000000)⟩, ⟨239, true, (84669/200000)⟩, ⟨269, false, (105661/250000)⟩, ⟨15, true, (154481/500000)⟩, ⟨14, true, (226197/500000)⟩, ⟨479, true, (25167/200000)⟩, ⟨379, true, (127609/1000000)⟩, ⟨246, true, (65623/500000)⟩, ⟨36, true, (19867/200000)⟩, ⟨369, true, (198421/1000000)⟩, ⟨126, true, (60817/500000)⟩, ⟨146, true, (13349/62500)⟩, ⟨17, true, (61481/500000)⟩, ⟨145, true, (350457/1000000)⟩, ⟨237, true, (169933/500000)⟩, ⟨45, true, (379213/1000000)⟩, ⟨457, true, (164457/1000000)⟩, ⟨347, true, (96873/500000)⟩, ⟨16, true, (14581/100000)⟩, ⟨469, true, (24167/100000)⟩, ⟨357, false, (573299/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨156, false, (279829/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 25, 26, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [25, 7, 38], ⟨139, true, (1118/3125)⟩⟩, ⟨.polynomial 36, [45, 7, 39], ⟨149, true, (62367/200000)⟩⟩, ⟨.polynomial 21, [41, 5], ⟨129, true, (163733/1000000)⟩⟩, ⟨.polynomial 37, [18, 25], ⟨234, true, (105733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [40, 50, 23, 13, 20, 54, 18], ⟨456, true, (6053/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [40, 17, 24, 62, 63, 54], ⟨346, true, (30919/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [41, 18, 25, 63, 39, 32], ⟨169, false, (92833/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [41, 27, 31, 64, 69, 3, 9], ⟨236, true, (66021/500000)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (66021/500000)⟩, ⟨169, false, (92833/200000)⟩, ⟨346, true, (30919/250000)⟩, ⟨456, true, (6053/31250)⟩, ⟨234, true, (105733/1000000)⟩, ⟨129, true, (163733/1000000)⟩, ⟨149, true, (62367/200000)⟩, ⟨139, true, (1118/3125)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 4,1, true⟩, [42, 28, 32, 65, 43, 6], ⟨146, false, (245373/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [40, 55, 20, 1, 10, 27, 53], ⟨467, true, (151363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [41, 56, 21, 2, 10, 57, 8], ⟨469, true, (120981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [33, 1, 63, 19, 71, 16, 24], ⟨16, true, (73003/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [39, 55, 56, 29, 17, 16], ⟨17, true, (15377/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [39, 51, 19, 57, 7, 59, 23], ⟨367, true, (114989/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [7, 51, 52, 54, 63, 8, 61], ⟨347, true, (48447/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 52, 53, 55, 29, 10, 60], ⟨457, true, (164759/1000000)⟩⟩]
def state24 : List Endpoint := [⟨457, true, (164759/1000000)⟩, ⟨347, true, (48447/250000)⟩, ⟨367, true, (114989/1000000)⟩, ⟨17, true, (15377/125000)⟩, ⟨16, true, (73003/500000)⟩, ⟨469, true, (120981/500000)⟩, ⟨467, true, (151363/1000000)⟩, ⟨146, false, (245373/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 23, [73, 72, 11], ⟨45, true, (23731/62500)⟩⟩, ⟨.polynomial 0, [74, 5, 29], ⟨14, true, (45259/100000)⟩⟩, ⟨.polynomial 24, [75, 42, 7], ⟨49, true, (6197/12500)⟩⟩, ⟨.polynomial 25, [74, 6, 62], ⟨15, true, (38627/125000)⟩⟩, ⟨.polynomial 26, [12, 31, 66], ⟨123, true, (86669/250000)⟩⟩, ⟨.polynomial 27, [13, 73, 7], ⟨237, true, (340031/1000000)⟩⟩, ⟨.polynomial 28, [6, 66, 65], ⟨145, true, (350759/1000000)⟩⟩, ⟨.polynomial 30, [5, 66, 3, 67, 50], ⟨17, true, (7691/62500)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (7691/62500)⟩, ⟨145, true, (350759/1000000)⟩, ⟨237, true, (340031/1000000)⟩, ⟨123, true, (86669/250000)⟩, ⟨15, true, (38627/125000)⟩, ⟨49, true, (6197/12500)⟩, ⟨14, true, (45259/100000)⟩, ⟨45, true, (23731/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 4, [73, 63, 70, 22, 52], ⟨146, true, (106821/500000)⟩⟩, ⟨.polynomial 5, [64, 86, 76, 7, 22, 82, 59], ⟨126, true, (60849/500000)⟩⟩, ⟨.polynomial 7, [72, 7, 65, 84, 25, 83, 61], ⟨369, true, (99249/500000)⟩⟩, ⟨.polynomial 40, [23, 15, 76, 86, 6, 84, 56], ⟨36, true, (99429/1000000)⟩⟩, ⟨.polynomial 8, [89, 74, 85, 7, 87, 77, 64], ⟨246, true, (4103/31250)⟩⟩, ⟨.polynomial 13, [78, 66, 75, 35, 23, 67, 20], ⟨379, true, (63857/500000)⟩⟩, ⟨.polynomial 33, [7, 67, 5, 71, 25, 68, 53], ⟨479, true, (5039/40000)⟩⟩, ⟨.polynomial 15, [88, 19, 6], ⟨14, true, (56581/125000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (56581/125000)⟩, ⟨479, true, (5039/40000)⟩, ⟨379, true, (63857/500000)⟩, ⟨246, true, (4103/31250)⟩, ⟨36, true, (99429/1000000)⟩, ⟨369, true, (99249/500000)⟩, ⟨126, true, (60849/500000)⟩, ⟨146, true, (106821/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨14, true, (56581/125000)⟩, ⟨479, true, (5039/40000)⟩, ⟨379, true, (63857/500000)⟩, ⟨246, true, (4103/31250)⟩, ⟨36, true, (99429/1000000)⟩, ⟨369, true, (99249/500000)⟩, ⟨126, true, (60849/500000)⟩, ⟨146, true, (106821/500000)⟩, ⟨17, true, (7691/62500)⟩, ⟨145, true, (350759/1000000)⟩, ⟨237, true, (340031/1000000)⟩, ⟨45, true, (23731/62500)⟩, ⟨457, true, (164759/1000000)⟩, ⟨347, true, (48447/250000)⟩, ⟨16, true, (73003/500000)⟩, ⟨469, true, (120981/500000)⟩, ⟨467, true, (151363/1000000)⟩, ⟨236, true, (66021/500000)⟩, ⟨357, false, (573299/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨156, false, (279829/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 20, 21, 22, 24, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [52, 8, 40], ⟨15, true, (4829/15625)⟩⟩, ⟨.polynomial 17, [18, 28, 6], ⟨269, false, (422449/1000000)⟩⟩, ⟨.polynomial 17, [19, 50, 7], ⟨239, true, (21177/50000)⟩⟩, ⟨.polynomial 18, [6, 52, 19], ⟨247, true, (375659/1000000)⟩⟩, ⟨.polynomial 19, [7, 52, 19], ⟨249, true, (233129/500000)⟩⟩, ⟨.polynomial 20, [27, 7, 40], ⟨139, true, (71573/200000)⟩⟩, ⟨.polynomial 36, [47, 7, 41], ⟨149, true, (12479/40000)⟩⟩, ⟨.polynomial 21, [43, 5], ⟨129, true, (81893/500000)⟩⟩]
def state27 : List Endpoint := [⟨129, true, (81893/500000)⟩, ⟨149, true, (12479/40000)⟩, ⟨139, true, (71573/200000)⟩, ⟨249, true, (233129/500000)⟩, ⟨247, true, (375659/1000000)⟩, ⟨239, true, (21177/50000)⟩, ⟨269, false, (422449/1000000)⟩, ⟨15, true, (4829/15625)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 37, [18, 27], ⟨234, true, (13223/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [42, 52, 23, 13, 20, 56, 18], ⟨456, true, (96921/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [42, 17, 24, 64, 65, 56], ⟨346, true, (7731/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [43, 18, 25, 65, 41, 34], ⟨169, false, (92831/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [43, 27, 33, 66, 71, 3, 9], ⟨236, true, (132073/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,1, true⟩, [44, 28, 34, 67, 45, 6], ⟨146, false, (490731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [42, 57, 20, 1, 10, 27, 55], ⟨467, true, (75707/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [43, 58, 21, 2, 10, 59, 8], ⟨469, true, (48409/200000)⟩⟩]
def state28 : List Endpoint := [⟨469, true, (48409/200000)⟩, ⟨467, true, (75707/500000)⟩, ⟨146, false, (490731/1000000)⟩, ⟨236, true, (132073/1000000)⟩, ⟨169, false, (92831/200000)⟩, ⟨346, true, (7731/62500)⟩, ⟨456, true, (96921/500000)⟩, ⟨234, true, (13223/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [35, 1, 65, 19, 73, 16, 24], ⟨16, true, (146059/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [41, 57, 58, 29, 17, 16], ⟨17, true, (1923/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [41, 53, 19, 59, 7, 61, 23], ⟨367, true, (23001/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [7, 53, 54, 56, 65, 8, 63], ⟨347, true, (193801/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 54, 55, 57, 29, 10, 62], ⟨457, true, (3297/20000)⟩⟩, ⟨.polynomial 23, [75, 74, 11], ⟨45, true, (189921/500000)⟩⟩, ⟨.polynomial 0, [76, 5, 29], ⟨14, true, (452701/1000000)⟩⟩, ⟨.polynomial 24, [77, 44, 7], ⟨49, true, (495843/1000000)⟩⟩]
def state29 : List Endpoint := [⟨49, true, (495843/1000000)⟩, ⟨14, true, (452701/1000000)⟩, ⟨45, true, (189921/500000)⟩, ⟨457, true, (3297/20000)⟩, ⟨347, true, (193801/1000000)⟩, ⟨367, true, (23001/200000)⟩, ⟨17, true, (1923/15625)⟩, ⟨16, true, (146059/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 25, [76, 6, 64], ⟨15, true, (19317/62500)⟩⟩, ⟨.polynomial 26, [12, 31, 68], ⟨123, true, (346771/1000000)⟩⟩, ⟨.polynomial 27, [13, 75, 7], ⟨237, true, (170039/500000)⟩⟩, ⟨.polynomial 28, [6, 68, 67], ⟨145, true, (7017/20000)⟩⟩, ⟨.polynomial 30, [5, 68, 3, 69, 52], ⟨17, true, (123083/1000000)⟩⟩, ⟨.polynomial 4, [75, 65, 72, 22, 54], ⟨146, true, (213661/1000000)⟩⟩, ⟨.polynomial 5, [66, 88, 78, 7, 22, 84, 61], ⟨126, true, (30429/250000)⟩⟩, ⟨.polynomial 7, [74, 7, 67, 86, 25, 85, 63], ⟨369, true, (99261/500000)⟩⟩]
def state30 : List Endpoint := [⟨369, true, (99261/500000)⟩, ⟨126, true, (30429/250000)⟩, ⟨146, true, (213661/1000000)⟩, ⟨17, true, (123083/1000000)⟩, ⟨145, true, (7017/20000)⟩, ⟨237, true, (170039/500000)⟩, ⟨123, true, (346771/1000000)⟩, ⟨15, true, (19317/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 40, [23, 15, 78, 88, 6, 86, 58], ⟨36, true, (49727/500000)⟩⟩, ⟨.polynomial 8, [91, 76, 87, 7, 89, 79, 66], ⟨246, true, (131309/1000000)⟩⟩, ⟨.polynomial 13, [80, 68, 77, 35, 23, 69, 20], ⟨379, true, (31937/250000)⟩⟩, ⟨.polynomial 33, [7, 69, 5, 73, 25, 70, 55], ⟨479, true, (126017/1000000)⟩⟩, ⟨.polynomial 15, [90, 19, 6], ⟨14, true, (5659/12500)⟩⟩, ⟨.polynomial 35, [89, 8, 77], ⟨15, true, (309083/1000000)⟩⟩, ⟨.polynomial 17, [25, 65, 6], ⟨269, false, (211197/500000)⟩⟩, ⟨.polynomial 17, [26, 87, 7], ⟨239, true, (84719/200000)⟩⟩]
def state31 : List Endpoint := [⟨239, true, (84719/200000)⟩, ⟨269, false, (211197/500000)⟩, ⟨15, true, (309083/1000000)⟩, ⟨14, true, (5659/12500)⟩, ⟨479, true, (126017/1000000)⟩, ⟨379, true, (31937/250000)⟩, ⟨246, true, (131309/1000000)⟩, ⟨36, true, (49727/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨239, true, (84719/200000)⟩, ⟨269, false, (211197/500000)⟩, ⟨15, true, (309083/1000000)⟩, ⟨14, true, (5659/12500)⟩, ⟨479, true, (126017/1000000)⟩, ⟨379, true, (31937/250000)⟩, ⟨246, true, (131309/1000000)⟩, ⟨36, true, (49727/500000)⟩, ⟨369, true, (99261/500000)⟩, ⟨126, true, (30429/250000)⟩, ⟨146, true, (213661/1000000)⟩, ⟨17, true, (123083/1000000)⟩, ⟨145, true, (7017/20000)⟩, ⟨237, true, (170039/500000)⟩, ⟨45, true, (189921/500000)⟩, ⟨457, true, (3297/20000)⟩, ⟨347, true, (193801/1000000)⟩, ⟨16, true, (146059/1000000)⟩, ⟨469, true, (48409/200000)⟩, ⟨467, true, (75707/500000)⟩, ⟨357, false, (573299/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨156, false, (279829/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 23, 24, 25, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 18, [6, 51, 19], ⟨247, true, (375723/1000000)⟩⟩, ⟨.polynomial 19, [7, 51, 19], ⟨249, true, (233177/500000)⟩⟩, ⟨.polynomial 20, [26, 7, 39], ⟨139, true, (357899/1000000)⟩⟩, ⟨.polynomial 36, [46, 7, 40], ⟨149, true, (312017/1000000)⟩⟩, ⟨.polynomial 21, [42, 5], ⟨129, true, (163801/1000000)⟩⟩, ⟨.polynomial 37, [18, 26], ⟨234, true, (105799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [41, 51, 23, 13, 20, 55, 18], ⟨456, true, (38777/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [41, 17, 24, 63, 64, 55], ⟨346, true, (61851/500000)⟩⟩]
def state32 : List Endpoint := [⟨346, true, (61851/500000)⟩, ⟨456, true, (38777/200000)⟩, ⟨234, true, (105799/1000000)⟩, ⟨129, true, (163801/1000000)⟩, ⟨149, true, (312017/1000000)⟩, ⟨139, true, (357899/1000000)⟩, ⟨249, true, (233177/500000)⟩, ⟨247, true, (375723/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [42, 18, 25, 64, 40, 33], ⟨169, false, (464151/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [42, 27, 32, 65, 70, 3, 9], ⟨236, true, (66041/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,1, true⟩, [43, 28, 33, 66, 44, 6], ⟨146, false, (245363/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [41, 56, 20, 1, 10, 27, 54], ⟨467, true, (37857/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [42, 57, 21, 2, 10, 58, 8], ⟨469, true, (242069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [34, 1, 64, 19, 72, 16, 24], ⟨16, true, (73037/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [40, 56, 57, 29, 17, 16], ⟨17, true, (7693/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [40, 52, 19, 58, 7, 60, 23], ⟨367, true, (11501/100000)⟩⟩]
def state33 : List Endpoint := [⟨367, true, (11501/100000)⟩, ⟨17, true, (7693/62500)⟩, ⟨16, true, (73037/500000)⟩, ⟨469, true, (242069/1000000)⟩, ⟨467, true, (37857/250000)⟩, ⟨146, false, (245363/500000)⟩, ⟨236, true, (66041/500000)⟩, ⟨169, false, (464151/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [7, 52, 53, 55, 64, 8, 62], ⟨347, true, (38761/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 53, 54, 56, 29, 10, 61], ⟨457, true, (82439/500000)⟩⟩, ⟨.polynomial 23, [74, 73, 11], ⟨45, true, (75977/200000)⟩⟩, ⟨.polynomial 0, [75, 5, 29], ⟨14, true, (90547/200000)⟩⟩, ⟨.polynomial 24, [76, 43, 7], ⟨49, true, (495867/1000000)⟩⟩, ⟨.polynomial 25, [75, 6, 63], ⟨15, true, (9659/31250)⟩⟩, ⟨.polynomial 26, [12, 31, 67], ⟨123, true, (173399/500000)⟩⟩, ⟨.polynomial 27, [13, 74, 7], ⟨237, true, (85023/250000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (85023/250000)⟩, ⟨123, true, (173399/500000)⟩, ⟨15, true, (9659/31250)⟩, ⟨49, true, (495867/1000000)⟩, ⟨14, true, (90547/200000)⟩, ⟨45, true, (75977/200000)⟩, ⟨457, true, (82439/500000)⟩, ⟨347, true, (38761/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 28, [6, 67, 66], ⟨145, true, (175439/500000)⟩⟩, ⟨.polynomial 30, [5, 67, 3, 68, 51], ⟨17, true, (30773/250000)⟩⟩, ⟨.polynomial 4, [74, 64, 71, 22, 53], ⟨146, true, (213667/1000000)⟩⟩, ⟨.polynomial 5, [65, 87, 77, 7, 22, 83, 60], ⟨126, true, (60861/500000)⟩⟩, ⟨.polynomial 7, [73, 7, 66, 85, 25, 84, 62], ⟨369, true, (198529/1000000)⟩⟩, ⟨.polynomial 40, [23, 15, 77, 87, 6, 85, 57], ⟨36, true, (99461/1000000)⟩⟩, ⟨.polynomial 8, [90, 75, 86, 7, 88, 78, 65], ⟨246, true, (131313/1000000)⟩⟩, ⟨.polynomial 13, [79, 67, 76, 35, 23, 68, 20], ⟨379, true, (127759/1000000)⟩⟩]
def state35 : List Endpoint := [⟨379, true, (127759/1000000)⟩, ⟨246, true, (131313/1000000)⟩, ⟨36, true, (99461/1000000)⟩, ⟨369, true, (198529/1000000)⟩, ⟨126, true, (60861/500000)⟩, ⟨146, true, (213667/1000000)⟩, ⟨17, true, (30773/250000)⟩, ⟨145, true, (175439/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨379, true, (127759/1000000)⟩, ⟨246, true, (131313/1000000)⟩, ⟨36, true, (99461/1000000)⟩, ⟨369, true, (198529/1000000)⟩, ⟨126, true, (60861/500000)⟩, ⟨146, true, (213667/1000000)⟩, ⟨17, true, (30773/250000)⟩, ⟨145, true, (175439/500000)⟩, ⟨237, true, (85023/250000)⟩, ⟨45, true, (75977/200000)⟩, ⟨457, true, (82439/500000)⟩, ⟨347, true, (38761/200000)⟩, ⟨16, true, (73037/500000)⟩, ⟨469, true, (242069/1000000)⟩, ⟨467, true, (37857/250000)⟩, ⟨236, true, (66041/500000)⟩, ⟨456, true, (38777/200000)⟩, ⟨357, false, (573299/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨156, false, (279829/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 18, 19, 20, 22, 25, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 33, [7, 33, 5, 37, 16, 34, 19], ⟨479, true, (12603/100000)⟩⟩, ⟨.polynomial 15, [54, 13, 6], ⟨14, true, (452741/1000000)⟩⟩, ⟨.polynomial 35, [53, 8, 41], ⟨15, true, (77273/250000)⟩⟩, ⟨.polynomial 17, [18, 29, 6], ⟨269, false, (211189/500000)⟩⟩, ⟨.polynomial 17, [19, 51, 7], ⟨239, true, (423611/1000000)⟩⟩, ⟨.polynomial 18, [6, 53, 19], ⟨247, true, (375741/1000000)⟩⟩, ⟨.polynomial 19, [7, 53, 19], ⟨249, true, (233191/500000)⟩⟩, ⟨.polynomial 20, [28, 7, 41], ⟨139, true, (35791/100000)⟩⟩]
def state36 : List Endpoint := [⟨139, true, (35791/100000)⟩, ⟨249, true, (233191/500000)⟩, ⟨247, true, (375741/1000000)⟩, ⟨239, true, (423611/1000000)⟩, ⟨269, false, (211189/500000)⟩, ⟨15, true, (77273/250000)⟩, ⟨14, true, (452741/1000000)⟩, ⟨479, true, (12603/100000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 36, [48, 7, 42], ⟨149, true, (31203/100000)⟩⟩, ⟨.polynomial 21, [44, 5], ⟨129, true, (81903/500000)⟩⟩, ⟨.polynomial 37, [18, 28], ⟨234, true, (105803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [43, 53, 23, 13, 20, 57, 18], ⟨456, true, (193897/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [43, 17, 24, 65, 66, 57], ⟨346, true, (15463/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [44, 18, 25, 66, 42, 35], ⟨169, false, (9283/20000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [44, 27, 34, 67, 72, 3, 9], ⟨236, true, (26417/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,1, true⟩, [45, 28, 35, 68, 46, 6], ⟨146, false, (19629/40000)⟩⟩]
def state37 : List Endpoint := [⟨146, false, (19629/40000)⟩, ⟨236, true, (26417/200000)⟩, ⟨169, false, (9283/20000)⟩, ⟨346, true, (15463/125000)⟩, ⟨456, true, (193897/1000000)⟩, ⟨234, true, (105803/1000000)⟩, ⟨129, true, (81903/500000)⟩, ⟨149, true, (31203/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [43, 58, 20, 1, 10, 27, 56], ⟨467, true, (18929/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [44, 59, 21, 2, 10, 60, 8], ⟨469, true, (60519/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [36, 1, 66, 19, 74, 16, 24], ⟨16, true, (146079/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [42, 58, 59, 29, 17, 16], ⟨17, true, (123093/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [42, 54, 19, 60, 7, 62, 23], ⟨367, true, (115011/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [7, 54, 55, 57, 66, 8, 64], ⟨347, true, (193807/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 55, 56, 58, 29, 10, 63], ⟨457, true, (82443/500000)⟩⟩, ⟨.polynomial 23, [76, 75, 11], ⟨45, true, (379897/1000000)⟩⟩]
def state38 : List Endpoint := [⟨45, true, (379897/1000000)⟩, ⟨457, true, (82443/500000)⟩, ⟨347, true, (193807/1000000)⟩, ⟨367, true, (115011/1000000)⟩, ⟨17, true, (123093/1000000)⟩, ⟨16, true, (146079/1000000)⟩, ⟨469, true, (60519/250000)⟩, ⟨467, true, (18929/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 0, [77, 5, 29], ⟨14, true, (226373/500000)⟩⟩, ⟨.polynomial 24, [78, 45, 7], ⟨49, true, (247937/500000)⟩⟩, ⟨.polynomial 25, [77, 6, 65], ⟨15, true, (309093/1000000)⟩⟩, ⟨.polynomial 26, [12, 31, 69], ⟨123, true, (346807/1000000)⟩⟩, ⟨.polynomial 27, [13, 76, 7], ⟨237, true, (5314/15625)⟩⟩, ⟨.polynomial 28, [6, 69, 68], ⟨145, true, (175443/500000)⟩⟩, ⟨.polynomial 30, [5, 69, 3, 70, 53], ⟨17, true, (61547/500000)⟩⟩, ⟨.polynomial 4, [76, 66, 73, 22, 55], ⟨146, true, (53417/250000)⟩⟩]
def state39 : List Endpoint := [⟨146, true, (53417/250000)⟩, ⟨17, true, (61547/500000)⟩, ⟨145, true, (175443/500000)⟩, ⟨237, true, (5314/15625)⟩, ⟨123, true, (346807/1000000)⟩, ⟨15, true, (309093/1000000)⟩, ⟨49, true, (247937/500000)⟩, ⟨14, true, (226373/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 5, [67, 89, 79, 7, 22, 85, 62], ⟨126, true, (121723/1000000)⟩⟩, ⟨.polynomial 7, [75, 7, 68, 87, 25, 86, 64], ⟨369, true, (198531/1000000)⟩⟩, ⟨.polynomial 40, [23, 15, 79, 89, 6, 87, 59], ⟨36, true, (99463/1000000)⟩⟩, ⟨.polynomial 8, [92, 77, 88, 7, 90, 80, 67], ⟨246, true, (65657/500000)⟩⟩, ⟨.polynomial 13, [81, 69, 78, 35, 23, 70, 20], ⟨379, true, (63881/500000)⟩⟩, ⟨.polynomial 33, [7, 70, 5, 74, 25, 71, 56], ⟨479, true, (63017/500000)⟩⟩, ⟨.polynomial 15, [91, 19, 6], ⟨14, true, (452747/1000000)⟩⟩, ⟨.polynomial 35, [90, 8, 78], ⟨15, true, (154547/500000)⟩⟩]
def state40 : List Endpoint := [⟨15, true, (154547/500000)⟩, ⟨14, true, (452747/1000000)⟩, ⟨479, true, (63017/500000)⟩, ⟨379, true, (63881/500000)⟩, ⟨246, true, (65657/500000)⟩, ⟨36, true, (99463/1000000)⟩, ⟨369, true, (198531/1000000)⟩, ⟨126, true, (121723/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨15, true, (154547/500000)⟩, ⟨14, true, (452747/1000000)⟩, ⟨479, true, (63017/500000)⟩, ⟨379, true, (63881/500000)⟩, ⟨246, true, (65657/500000)⟩, ⟨36, true, (99463/1000000)⟩, ⟨369, true, (198531/1000000)⟩, ⟨126, true, (121723/1000000)⟩, ⟨146, true, (53417/250000)⟩, ⟨17, true, (61547/500000)⟩, ⟨145, true, (175443/500000)⟩, ⟨237, true, (5314/15625)⟩, ⟨45, true, (379897/1000000)⟩, ⟨347, true, (193807/1000000)⟩, ⟨16, true, (146079/1000000)⟩, ⟨469, true, (60519/250000)⟩, ⟨467, true, (18929/125000)⟩, ⟨236, true, (26417/200000)⟩, ⟨169, false, (9283/20000)⟩, ⟨346, true, (15463/125000)⟩, ⟨357, false, (573299/1000000)⟩, ⟨247, false, (352371/500000)⟩, ⟨156, false, (279829/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 18, 21, 22, 23, 25, 26, 27, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 93, 94, 95, 96, 98] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 17, [17, 49, 6], ⟨239, true, (6619/15625)⟩⟩, ⟨.polynomial 18, [5, 51, 17], ⟨247, true, (187873/500000)⟩⟩, ⟨.polynomial 19, [6, 51, 17], ⟨249, true, (46639/100000)⟩⟩, ⟨.polynomial 20, [27, 6, 39], ⟨139, true, (357913/1000000)⟩⟩, ⟨.polynomial 36, [46, 6, 40], ⟨149, true, (156017/500000)⟩⟩, ⟨.polynomial 37, [16, 26], ⟨234, true, (26451/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [40, 50, 20, 11, 18, 54, 16], ⟨456, true, (193901/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [39, 22, 30, 60, 64, 1, 6], ⟨236, true, (66043/500000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (66043/500000)⟩, ⟨456, true, (193901/1000000)⟩, ⟨234, true, (26451/250000)⟩, ⟨149, true, (156017/500000)⟩, ⟨139, true, (357913/1000000)⟩, ⟨249, true, (46639/100000)⟩, ⟨247, true, (187873/500000)⟩, ⟨239, true, (6619/15625)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 4,1, true⟩, [40, 23, 31, 61, 41, 3], ⟨146, false, (122681/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [38, 53, 16, 1, 7, 22, 51], ⟨467, true, (75717/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [39, 54, 17, 2, 7, 55, 5], ⟨469, true, (121039/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [32, 1, 61, 15, 67, 12, 20], ⟨16, true, (913/6250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, true⟩, [33, 2, 62, 16, 42, 60, 32], ⟨356, false, (301921/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [38, 49, 15, 55, 32, 57, 19], ⟨367, true, (28753/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [32, 49, 50, 52, 24, 7, 57], ⟨457, true, (20611/125000)⟩⟩, ⟨.polynomial 0, [68, 3, 23], ⟨14, true, (113187/250000)⟩⟩]
def state42 : List Endpoint := [⟨14, true, (113187/250000)⟩, ⟨457, true, (20611/125000)⟩, ⟨367, true, (28753/250000)⟩, ⟨356, false, (301921/500000)⟩, ⟨16, true, (913/6250)⟩, ⟨469, true, (121039/500000)⟩, ⟨467, true, (75717/500000)⟩, ⟨146, false, (122681/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 24, [69, 39, 5], ⟨49, true, (123969/250000)⟩⟩, ⟨.polynomial 26, [9, 24, 61], ⟨123, true, (346809/1000000)⟩⟩, ⟨.polynomial 27, [10, 68, 4], ⟨237, true, (170049/500000)⟩⟩, ⟨.polynomial 28, [4, 61, 60], ⟨145, true, (43861/125000)⟩⟩, ⟨.polynomial 30, [4, 61, 20, 62, 46], ⟨17, true, (24619/200000)⟩⟩, ⟨.polynomial 4, [68, 58, 65, 16, 48], ⟨146, true, (213669/1000000)⟩⟩, ⟨.polynomial 7, [66, 5, 59, 76, 18, 75, 55], ⟨369, true, (49633/250000)⟩⟩, ⟨.polynomial 40, [17, 11, 70, 78, 5, 76, 51], ⟨36, true, (12433/125000)⟩⟩]
def state43 : List Endpoint := [⟨36, true, (12433/125000)⟩, ⟨369, true, (49633/250000)⟩, ⟨146, true, (213669/1000000)⟩, ⟨17, true, (24619/200000)⟩, ⟨145, true, (43861/125000)⟩, ⟨237, true, (170049/500000)⟩, ⟨123, true, (346809/1000000)⟩, ⟨49, true, (123969/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨36, true, (12433/125000)⟩, ⟨369, true, (49633/250000)⟩, ⟨146, true, (213669/1000000)⟩, ⟨17, true, (24619/200000)⟩, ⟨145, true, (43861/125000)⟩, ⟨237, true, (170049/500000)⟩, ⟨49, true, (123969/250000)⟩, ⟨356, false, (301921/500000)⟩, ⟨16, true, (913/6250)⟩, ⟨467, true, (75717/500000)⟩, ⟨146, false, (122681/250000)⟩, ⟨236, true, (66043/500000)⟩, ⟨456, true, (193901/1000000)⟩, ⟨479, true, (63017/500000)⟩, ⟨246, true, (65657/500000)⟩, ⟨346, true, (15463/125000)⟩, ⟨247, false, (352371/500000)⟩, ⟨156, false, (279829/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 7, 11, 12, 14, 15, 16, 17, 26, 28, 43, 45, 46, 47, 49, 51, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 73, 74, 75, 76, 77, 80, 81] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 13, [33, 23, 31, 13, 15, 24, 10], ⟨379, true, (127763/1000000)⟩⟩, ⟨.polynomial 33, [5, 24, 3, 28, 13, 25, 18], ⟨479, true, (25207/200000)⟩⟩, ⟨.polynomial 41, [2, 10, 33], ⟨13, true, (21159/62500)⟩⟩, ⟨.polynomial 34, [3, 21, 4], ⟨39, true, (229397/500000)⟩⟩, ⟨.polynomial 15, [42, 12, 6], ⟨14, true, (452749/1000000)⟩⟩, ⟨.polynomial 17, [16, 39, 6], ⟨239, true, (211809/500000)⟩⟩, ⟨.polynomial 36, [36, 4, 30], ⟨149, true, (62407/200000)⟩⟩, ⟨.polynomial 42, [11], ⟨134, false, (81139/125000)⟩⟩]
def state44 : List Endpoint := [⟨134, false, (81139/125000)⟩, ⟨149, true, (62407/200000)⟩, ⟨239, true, (211809/500000)⟩, ⟨14, true, (452749/1000000)⟩, ⟨39, true, (229397/500000)⟩, ⟨13, true, (21159/62500)⟩, ⟨479, true, (25207/200000)⟩, ⟨379, true, (127763/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [30, 10, 16, 46, 29, 27], ⟨169, false, (464149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [25, 18, 44, 23, 48, 4, 12], ⟨16, true, (146081/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,1, false⟩, [1, 33, 34, 36, 41, 30], ⟨137, false, (19743/50000)⟩⟩]
def state45 : List Endpoint := [⟨137, false, (19743/50000)⟩, ⟨16, true, (146081/1000000)⟩, ⟨169, false, (464149/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-229397/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-21159/62500),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-123969/250000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-452749/1000000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-211809/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((81139/125000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-62407/200000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-66043/500000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-146081/1000000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-170049/500000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-24619/200000),[])]
def factor13 : Polynomial := [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5]), ((19743/50000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-127763/1000000),[])]
def factor15 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor32 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2]),(-1,[4])]
def factor35 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation38
def factor38 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation39
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation39
def factor39 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation40
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (323761/250000)
end CoordinateRelation40
def factor40 : Polynomial := [((301921/500000),[4, 13]), ((345601/500000),[2, 13]), ((-301921/500000),[12]), ((-345601/500000),[2]), ((-323761/250000),[6, 13]), ((323761/250000),[6]), ((323761/250000),[7, 12]), ((-323761/250000),[4, 7])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (229397/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((229397/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (21159/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((21159/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (123969/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((123969/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (452749/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((452749/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (211809/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((211809/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨134, false, (81139/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((81139/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (62407/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((62407/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (66043/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((66043/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (146081/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((146081/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨237, true, (170049/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((170049/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (24619/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((24619/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, false, (19743/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,1,7)) ≤ (((19743/50000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (127763/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((127763/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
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
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation39.terms (by simpa [CoordinateRelation39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (301921/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((301921/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((130641/1000000),(384423/1000000)), ((2099/15625),(77929/200000)), ((290041/500000),(837521/1000000)), ((429727/1000000),(35151/50000)), ((290041/500000),(837521/1000000)), ((1823/3125),(82293/100000)), ((34313/125000),(88983/200000)), ((37299/125000),(14571/31250)), ((83311/500000),(205241/500000)), ((611577/1000000),(823041/1000000)), ((382623/500000),1), ((130641/1000000),(49609/100000)), ((156153/500000),(31657/55000)), ((201139/250000),1)]

def box0 : Box := [((31/251),(211873/500000)), ((31/251),(452877/1000000)), ((281/625),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((288127/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((328273/500000),1)]
def cutGroup0 : List Cut := [⟨0,13,true,(565843/1000000)⟩, ⟨1,0,false,(490247/1000000)⟩, ⟨1,2,true,(281/625)⟩, ⟨1,5,true,(509753/1000000)⟩, ⟨2,13,true,(328273/500000)⟩, ⟨3,0,false,(211873/500000)⟩, ⟨3,5,true,(288127/500000)⟩, ⟨4,1,false,(452877/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(211873/500000)), ((31/251),(452877/1000000)), ((547123/1000000),(220/251)), ((23343/55000),(35471/50000)), ((23343/55000),(220/251)), ((288127/500000),(220/251)), ((194001/1000000),(23799/40000)), ((35083/200000),(576389/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((358521/500000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((160179/200000),1)]
def cutGroup1 : List Cut := [⟨4,2,true,(547123/1000000)⟩, ⟨5,10,true,(358521/500000)⟩, ⟨6,3,false,(35471/50000)⟩, ⟨7,13,true,(160179/200000)⟩, ⟨8,7,true,(35083/200000)⟩, ⟨9,6,true,(194001/1000000)⟩, ⟨10,6,false,(23799/40000)⟩, ⟨10,7,false,(576389/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(211873/500000)), ((31/251),(452877/1000000)), ((547123/1000000),(220/251)), ((23343/55000),(35471/50000)), ((23343/55000),(220/251)), ((288127/500000),(220/251)), ((237609/1000000),(23799/40000)), ((57601/200000),(576389/1000000)), ((6539/40000),(2057/4000)), ((147793/250000),(220/251)), ((358521/500000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((160179/200000),1)]
def cutGroup2 : List Cut := [⟨11,9,true,(28229/62500)⟩, ⟨12,8,true,(6539/40000)⟩, ⟨13,8,false,(87533/100000)⟩, ⟨14,8,false,(30641/50000)⟩, ⟨15,6,true,(237609/1000000)⟩, ⟨16,8,false,(2057/4000)⟩, ⟨17,9,true,(147793/250000)⟩, ⟨18,7,true,(57601/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(211873/500000)), ((12451/100000),(452877/1000000)), ((547123/1000000),(420637/500000)), ((53113/125000),(35471/50000)), ((530673/1000000),(420637/500000)), ((288127/500000),(27201/31250)), ((237609/1000000),(23799/40000)), ((57601/200000),(576389/1000000)), ((6539/40000),(2057/4000)), ((147793/250000),(220/251)), ((358521/500000),1), ((31/251),(504067/1000000)), ((12451/100000),(31657/55000)), ((160179/200000),1)]
def cutGroup3 : List Cut := [⟨19,2,false,(420637/500000)⟩, ⟨19,11,false,(504067/1000000)⟩, ⟨20,4,false,(420637/500000)⟩, ⟨21,5,false,(27201/31250)⟩, ⟨22,12,true,(12451/100000)⟩, ⟨23,1,true,(12451/100000)⟩, ⟨24,3,true,(53113/125000)⟩, ⟨25,4,true,(530673/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((129749/1000000),(417683/1000000)), ((125559/1000000),(52207/125000)), ((549177/1000000),(420637/500000)), ((53113/125000),(35471/50000)), ((530673/1000000),(420637/500000)), ((291249/500000),(27201/31250)), ((237609/1000000),(23799/40000)), ((57601/200000),(576389/1000000)), ((6539/40000),(2057/4000)), ((147793/250000),(220/251)), ((358521/500000),1), ((129939/1000000),(504067/1000000)), ((125559/1000000),(31657/55000)), ((160179/200000),1)]
def cutGroup4 : List Cut := [⟨26,0,true,(129749/1000000)⟩, ⟨27,1,true,(125559/1000000)⟩, ⟨3,0,false,(417683/1000000)⟩, ⟨3,5,true,(291249/500000)⟩, ⟨28,12,true,(125559/1000000)⟩, ⟨29,11,true,(129939/1000000)⟩, ⟨4,1,false,(52207/125000)⟩, ⟨4,2,true,(549177/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((129749/1000000),(417683/1000000)), ((125559/1000000),(52207/125000)), ((549177/1000000),(104939/125000)), ((53113/125000),(175949/250000)), ((530673/1000000),(420637/500000)), ((291249/500000),(870061/1000000)), ((237609/1000000),(454731/1000000)), ((57601/200000),(529341/1000000)), ((6539/40000),(2057/4000)), ((147793/250000),(220/251)), ((762843/1000000),1), ((129939/1000000),(503131/1000000)), ((125559/1000000),(31657/55000)), ((50239/62500),1)]
def cutGroup5 : List Cut := [⟨5,2,false,(104939/125000)⟩, ⟨5,10,true,(762843/1000000)⟩, ⟨5,11,false,(503131/1000000)⟩, ⟨6,3,false,(175949/250000)⟩, ⟨7,13,true,(50239/62500)⟩, ⟨30,5,false,(870061/1000000)⟩, ⟨31,7,false,(529341/1000000)⟩, ⟨10,6,false,(454731/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((129749/1000000),(417683/1000000)), ((125559/1000000),(52207/125000)), ((549177/1000000),(104939/125000)), ((53113/125000),(175949/250000)), ((530673/1000000),(420637/500000)), ((291249/500000),(870061/1000000)), ((25039/100000),(454731/1000000)), ((74163/250000),(128257/250000)), ((83137/500000),(208813/500000)), ((304841/500000),(838943/1000000)), ((762843/1000000),1), ((129939/1000000),(503131/1000000)), ((125559/1000000),(31657/55000)), ((50239/62500),1)]
def cutGroup6 : List Cut := [⟨10,7,false,(128257/250000)⟩, ⟨32,9,false,(870061/1000000)⟩, ⟨12,8,true,(83137/500000)⟩, ⟨33,9,false,(838943/1000000)⟩, ⟨15,6,true,(25039/100000)⟩, ⟨16,8,false,(208813/500000)⟩, ⟨17,9,true,(304841/500000)⟩, ⟨18,7,true,(74163/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((6513/50000),(417683/1000000)), ((125559/1000000),(52207/125000)), ((549177/1000000),(837849/1000000)), ((53113/125000),(175949/250000)), ((530673/1000000),(837849/1000000)), ((291249/500000),(217359/250000)), ((25039/100000),(454731/1000000)), ((74163/250000),(128257/250000)), ((83137/500000),(208813/500000)), ((304841/500000),(838943/1000000)), ((762843/1000000),1), ((6513/50000),(497507/1000000)), ((25163/200000),(31657/55000)), ((50239/62500),1)]
def cutGroup7 : List Cut := [⟨34,4,false,(104939/125000)⟩, ⟨35,0,true,(6513/50000)⟩, ⟨36,11,true,(6513/50000)⟩, ⟨19,2,false,(837849/1000000)⟩, ⟨19,11,false,(497507/1000000)⟩, ⟨20,4,false,(837849/1000000)⟩, ⟨21,5,false,(217359/250000)⟩, ⟨22,12,true,(25163/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((130611/1000000),(416687/1000000)), ((1007/8000),(52207/125000)), ((549177/1000000),(837849/1000000)), ((425539/1000000),(175949/250000)), ((535133/1000000),(837849/1000000)), ((1823/3125),(217359/250000)), ((25039/100000),(454731/1000000)), ((74163/250000),(128257/250000)), ((83137/500000),(208813/500000)), ((304841/500000),(838943/1000000)), ((762843/1000000),1), ((6513/50000),(497507/1000000)), ((1007/8000),(31657/55000)), ((50239/62500),1)]
def cutGroup8 : List Cut := [⟨23,1,true,(25163/200000)⟩, ⟨24,3,true,(425539/1000000)⟩, ⟨25,4,true,(535133/1000000)⟩, ⟨26,0,true,(130611/1000000)⟩, ⟨27,1,true,(1007/8000)⟩, ⟨3,0,false,(416687/1000000)⟩, ⟨3,5,true,(1823/3125)⟩, ⟨28,12,true,(1007/8000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((130611/1000000),(416687/1000000)), ((1007/8000),(414231/1000000)), ((549493/1000000),(418873/500000)), ((425539/1000000),(35151/50000)), ((535133/1000000),(837849/1000000)), ((1823/3125),(217359/250000)), ((25039/100000),(454731/1000000)), ((74163/250000),(128257/250000)), ((83137/500000),(208813/500000)), ((304841/500000),(838943/1000000)), ((382623/500000),1), ((65311/500000),(248681/500000)), ((1007/8000),(31657/55000)), ((201139/250000),1)]
def cutGroup9 : List Cut := [⟨29,11,true,(65311/500000)⟩, ⟨4,1,false,(414231/1000000)⟩, ⟨4,2,true,(549493/1000000)⟩, ⟨5,2,false,(418873/500000)⟩, ⟨5,10,true,(382623/500000)⟩, ⟨5,11,false,(248681/500000)⟩, ⟨6,3,false,(35151/50000)⟩, ⟨7,13,true,(201139/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((130611/1000000),(416687/1000000)), ((1007/8000),(414231/1000000)), ((549493/1000000),(418873/500000)), ((425539/1000000),(35151/50000)), ((550573/1000000),(837849/1000000)), ((1823/3125),(434689/500000)), ((253557/1000000),(88983/200000)), ((74163/250000),(60981/125000)), ((83311/500000),(208813/500000)), ((304841/500000),(823041/1000000)), ((382623/500000),1), ((65311/500000),(248681/500000)), ((156153/500000),(31657/55000)), ((201139/250000),1)]
def cutGroup10 : List Cut := [⟨30,5,false,(434689/500000)⟩, ⟨31,7,false,(60981/125000)⟩, ⟨31,12,true,(156153/500000)⟩, ⟨10,6,false,(88983/200000)⟩, ⟨32,4,true,(550573/1000000)⟩, ⟨32,9,false,(823041/1000000)⟩, ⟨12,8,true,(83311/500000)⟩, ⟨15,6,true,(253557/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((130611/1000000),(384423/1000000)), ((1007/8000),(77929/200000)), ((550573/1000000),(418873/500000)), ((425539/1000000),(35151/50000)), ((550573/1000000),(418873/500000)), ((1823/3125),(434689/500000)), ((34313/125000),(88983/200000)), ((37299/125000),(60981/125000)), ((83311/500000),(205241/500000)), ((611577/1000000),(823041/1000000)), ((382623/500000),1), ((65311/500000),(248681/500000)), ((156153/500000),(31657/55000)), ((201139/250000),1)]
def cutGroup11 : List Cut := [⟨16,8,false,(205241/500000)⟩, ⟨17,9,true,(611577/1000000)⟩, ⟨18,0,false,(384423/1000000)⟩, ⟨18,7,true,(37299/125000)⟩, ⟨37,1,false,(77929/200000)⟩, ⟨37,6,true,(34313/125000)⟩, ⟨34,2,true,(550573/1000000)⟩, ⟨34,4,false,(418873/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((130641/1000000),(384423/1000000)), ((2099/15625),(77929/200000)), ((550573/1000000),(837521/1000000)), ((429727/1000000),(35151/50000)), ((550573/1000000),(837521/1000000)), ((1823/3125),(82293/100000)), ((34313/125000),(88983/200000)), ((37299/125000),(60981/125000)), ((83311/500000),(205241/500000)), ((611577/1000000),(823041/1000000)), ((382623/500000),1), ((130641/1000000),(49609/100000)), ((156153/500000),(31657/55000)), ((201139/250000),1)]
def cutGroup12 : List Cut := [⟨35,0,true,(130641/1000000)⟩, ⟨36,11,true,(130641/1000000)⟩, ⟨19,2,false,(837521/1000000)⟩, ⟨19,11,false,(49609/100000)⟩, ⟨20,4,false,(837521/1000000)⟩, ⟨21,5,false,(82293/100000)⟩, ⟨23,1,true,(2099/15625)⟩, ⟨24,3,true,(429727/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨38,2,true,(566937/1000000)⟩, ⟨25,4,true,(290041/500000)⟩, ⟨39,2,true,(290041/500000)⟩, ⟨40,7,false,(14571/31250)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hACP hAEP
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  exact coordinate_bounds p hs hstate45

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,2,7) false, Bracket.fact (2,9,6) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-97910637867/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-48187833123/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1126226483/137500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-12799139639/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-9990990927/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-41910503901/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((1768999279/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-3418336061/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-219371905447/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-135167/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-106/625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-9746874761/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-168481829/1074218750))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((24755617747/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-7356468563/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-29557393069/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-2554206429/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((7887430263/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (7,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb21 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,1) true) :: tb18
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht18 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb22 := (Bracket.fact (2,9,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (9,2,7) false) := by
    apply Bracket.fact_intro (9,2,7) false
    change sarea (W 9) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 9 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (9,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (9,2,7) true) :: tb22
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,2,7) true hp,ht22⟩
    have hl := p.domain.triangle_checked (t := (2,6,9)) (sg := true) (ps := [7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 true
          [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((3218427197/12500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb23 := (Bracket.fact (9,2,7) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨169, false, (16750607931/44000000000)⟩, ⟨156, false, (129523172337/250000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨456, false, (234440355469/500000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨138, false, (7916699989/12500000000)⟩, ⟨356, false, (563017/1000000)⟩, ⟨135, false, (837521/1000000)⟩, ⟨345, false, (209959/500000)⟩, ⟨129, false, (119384756873/220000000000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨249, false, (78918548581/100000000000)⟩, ⟨247, false, (349301399151/500000000000)⟩, ⟨124, false, (157582377/195312500)⟩, ⟨245, false, (337057454329/500000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨19, false, (21915792873/55000000000)⟩, ⟨15, false, (579806575569/1000000000000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨47, false, (160641423127/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨469, true, (168481829/1074218750)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (62338038681/500000000000)⟩, ⟨456, true, (25414465199/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (290041/500000)⟩, ⟨349, true, (2676143724201/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨346, true, (36677016253/200000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨125, true, (616197479/1562500000)⟩, ⟨249, true, (12386944469/34375000000)⟩, ⟨247, true, (41910503901/125000000000)⟩, ⟨124, true, (104699533943/200000000000)⟩, ⟨245, true, (3693615181/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (290041/500000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨29, true, (65665506793/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (96284351593/500000000000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (16750607931/44000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((16750607931/44000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (129523172337/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((129523172337/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (27778759881/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((27778759881/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (234440355469/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((234440355469/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (545310863793/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((545310863793/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (11768558981/17187500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((11768558981/17187500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (7916699989/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((7916699989/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (563017/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((563017/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (837521/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((837521/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (209959/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((209959/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (119384756873/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((119384756873/220000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (18955389917/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((18955389917/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (78918548581/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((78918548581/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (349301399151/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((349301399151/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (157582377/195312500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((157582377/195312500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (337057454329/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((337057454329/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (11573440641/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((11573440641/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (140637/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((140637/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (21915792873/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((21915792873/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (579806575569/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((579806575569/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (193988161921/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((193988161921/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,7) true (160641423127/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 true
              [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((160641423127/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (692289/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((692289/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,1) true (579806575569/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((579806575569/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (168481829/1074218750) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-168481829/1074218750))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (62338038681/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-62338038681/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (25414465199/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-25414465199/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (290041/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-290041/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (2676143724201/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-2676143724201/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (35359825967/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-35359825967/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (36677016253/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-36677016253/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (454689136207/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-454689136207/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (162479/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-162479/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (616197479/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-616197479/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (12386944469/34375000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-12386944469/34375000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,7) true (41910503901/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-41910503901/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (104699533943/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-104699533943/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (3693615181/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-3693615181/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (290041/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-290041/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (76033851263/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-76033851263/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (65665506793/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-65665506793/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (96284351593/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-96284351593/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (2669047139/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2669047139/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,4,5,7⟩
def clause : Clause := [[(-1,[249, 579]), (1,[259, 479]), (-1,[279, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 2 3 6 7
def clause : Clause := [[(1,[236, 47]), (-1,[367, 24]), (-1,[267, 34]), (-1,[237, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(1,[126, 49]), (-1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (-1,[156, 34]), (-1,[136, 45]), (1,[356, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 0 4 1 6
def clause : Clause := [[(-1,[14, 269]), (-1,[146, 29]), (1,[16, 249]), (-1,[46, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (1,[246, 13]), (-1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 5 1 6 7 9
def clause : Clause := [[(-1,[167, 459]), (-1,[679, 145]), (-1,[179, 456]), (1,[169, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 9 0 2 3 1
def clause : Clause := [[(-1,[23, 169]), (1,[123, 69]), (-1,[13, 269]), (-1,[12, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 3 5 1 6
def clause : Clause := [[(-1,[135, 679]), (1,[156, 379]), (-1,[136, 579]), (-1,[356, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (9,6,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [[(-1,[146, 179]), (-1,[147, 169]), (1,[149, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨9,4,5,6,7⟩
def clause : Clause := [[(-1,[459, 679]), (-1,[469, 579]), (1,[479, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 7 0 3 4 6
def clause : Clause := [[(-1,[34, 267]), (-1,[346, 27]), (-1,[46, 237]), (1,[36, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 5 1 2 4 7 9
def clause : Clause := [[(-1,[247, 159]), (1,[479, 125]), (-1,[279, 145]), (-1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 5 1 3 6 7 9
def clause : Clause := [[(-1,[367, 159]), (-1,[679, 135]), (1,[379, 156]), (-1,[369, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 6 9 4 5 1 7
def clause : Clause := [[(-1,[145, 679]), (-1,[157, 469]), (-1,[147, 569]), (1,[457, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨0,3,4,6,9⟩
def clause : Clause := [[(-1,[34, 69]), (1,[36, 49]), (-1,[39, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,4,5,6,7⟩
def clause : Clause := [[(1,[145, 167]), (-1,[146, 157]), (-1,[147, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 4 2 3 6 9
def clause : Clause := [[(1,[236, 49]), (-1,[369, 24]), (-1,[269, 34]), (-1,[239, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,2,0,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    signed_clause hs C69.terms (by
      have h := p.upper_area.1
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [65, 63, 39], ⟨45, true, (77863/200000)⟩⟩, ⟨.polynomial 1, [66, 62, 34], ⟨49, true, (342841/1000000)⟩⟩, ⟨.polynomial 2, [40, 37, 33], ⟨145, true, (77669/250000)⟩⟩, ⟨.polynomial 2, [7, 38, 34], ⟨457, false, (359311/1000000)⟩⟩, ⟨.polynomial 3, [6, 39, 30], ⟨479, false, (319069/1000000)⟩⟩, ⟨.polynomial 4, [73, 68, 72, 70, 28], ⟨36, true, (119177/1000000)⟩⟩, ⟨.polynomial 5, [66, 50, 64, 53, 12], ⟨234, true, (13467/125000)⟩⟩, ⟨.polynomial 6, [63, 38, 60, 42, 11], ⟨127, true, (156537/1000000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (156537/1000000)⟩, ⟨234, true, (13467/125000)⟩, ⟨36, true, (119177/1000000)⟩, ⟨479, false, (319069/1000000)⟩, ⟨457, false, (359311/1000000)⟩, ⟨145, true, (77669/250000)⟩, ⟨49, true, (342841/1000000)⟩, ⟨45, true, (77863/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [55, 39, 50, 43, 12], ⟨137, true, (88237/500000)⟩⟩, ⟨.polynomial 8, [56, 36, 50, 43, 14], ⟨146, true, (44633/200000)⟩⟩, ⟨.polynomial 9, [52, 37, 51, 40, 11], ⟨139, true, (82269/250000)⟩⟩, ⟨.polynomial 10, [75, 42, 73, 46, 7], ⟨17, true, (24071/250000)⟩⟩, ⟨.polynomial 11, [66, 41, 61, 48, 7], ⟨259, true, (66069/500000)⟩⟩, ⟨.polynomial 12, [53, 86, 64, 81, 72, 78, 34], ⟨236, true, (109121/1000000)⟩⟩, ⟨.polynomial 13, [41, 87, 64, 80, 66, 79, 34], ⟨126, true, (128297/1000000)⟩⟩, ⟨.polynomial 14, [57, 80, 47, 83, 56, 14, 37], ⟨356, true, (50559/200000)⟩⟩]
def state1 : List Endpoint := [⟨356, true, (50559/200000)⟩, ⟨126, true, (128297/1000000)⟩, ⟨236, true, (109121/1000000)⟩, ⟨259, true, (66069/500000)⟩, ⟨17, true, (24071/250000)⟩, ⟨139, true, (82269/250000)⟩, ⟨146, true, (44633/200000)⟩, ⟨137, true, (88237/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [58, 81, 48, 84, 57, 15, 23], ⟨14, true, (310839/1000000)⟩⟩, ⟨.polynomial 15, [58, 15, 44, 85, 6, 82, 39], ⟨369, true, (212833/1000000)⟩⟩, ⟨.polynomial 16, [1, 68, 8, 87, 83, 70, 30], ⟨16, true, (53323/500000)⟩⟩, ⟨.polynomial 17, [92, 60, 84, 79, 89, 66, 43], ⟨246, true, (145081/1000000)⟩⟩, ⟨.polynomial 18, [19, 61, 83, 67, 85, 62, 44], ⟨456, true, (228421/1000000)⟩⟩, ⟨.polynomial 18, [20, 62, 84, 68, 86, 63, 24], ⟨13, true, (282459/1000000)⟩⟩, ⟨.polynomial 19, [2, 13, 73, 69, 77, 63, 38], ⟨467, true, (171203/1000000)⟩⟩, ⟨.polynomial 20, [3, 12, 73, 70, 77, 64, 39], ⟨469, true, (21349/100000)⟩⟩]
def state2 : List Endpoint := [⟨469, true, (21349/100000)⟩, ⟨467, true, (171203/1000000)⟩, ⟨13, true, (282459/1000000)⟩, ⟨456, true, (228421/1000000)⟩, ⟨246, true, (145081/1000000)⟩, ⟨16, true, (53323/500000)⟩, ⟨369, true, (212833/1000000)⟩, ⟨14, true, (310839/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [52, 60, 49, 21, 50, 3, 24], ⟨457, true, (77207/500000)⟩⟩, ⟨.polynomial 22, [54, 81, 74, 22, 12, 60, 27], ⟨257, true, (17793/100000)⟩⟩, ⟨.polynomial 23, [100, 53, 4, 76, 97, 8, 42], ⟨69, true, (62219/500000)⟩⟩, ⟨.polynomial 24, [84, 53, 24, 76, 83, 56, 38], ⟨479, true, (433/3125)⟩⟩, ⟨.polynomial 25, [70, 53, 69, 57, 12, 54, 29], ⟨379, true, (166199/1000000)⟩⟩, ⟨.polynomial 26, [94, 92, 8], ⟨45, true, (414421/1000000)⟩⟩, ⟨.polynomial 27, [95, 11, 20], ⟨14, true, (422811/1000000)⟩⟩, ⟨.polynomial 28, [96, 4, 7], ⟨49, true, (26933/62500)⟩⟩]
def state3 : List Endpoint := [⟨49, true, (26933/62500)⟩, ⟨14, true, (422811/1000000)⟩, ⟨45, true, (414421/1000000)⟩, ⟨379, true, (166199/1000000)⟩, ⟨479, true, (433/3125)⟩, ⟨69, true, (62219/500000)⟩, ⟨257, true, (17793/100000)⟩, ⟨457, true, (77207/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨49, true, (26933/62500)⟩, ⟨14, true, (422811/1000000)⟩, ⟨45, true, (414421/1000000)⟩, ⟨379, true, (166199/1000000)⟩, ⟨479, true, (433/3125)⟩, ⟨257, true, (17793/100000)⟩, ⟨457, true, (77207/500000)⟩, ⟨469, true, (21349/100000)⟩, ⟨467, true, (171203/1000000)⟩, ⟨246, true, (145081/1000000)⟩, ⟨16, true, (53323/500000)⟩, ⟨369, true, (212833/1000000)⟩, ⟨356, true, (50559/200000)⟩, ⟨126, true, (128297/1000000)⟩, ⟨236, true, (109121/1000000)⟩, ⟨17, true, (24071/250000)⟩, ⟨146, true, (44633/200000)⟩, ⟨137, true, (88237/500000)⟩, ⟨127, true, (156537/1000000)⟩, ⟨234, true, (13467/125000)⟩, ⟨36, true, (119177/1000000)⟩, ⟨169, false, (16750607931/44000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨135, false, (837521/1000000)⟩, ⟨345, false, (209959/500000)⟩, ⟨129, false, (119384756873/220000000000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨247, false, (349301399151/500000000000)⟩, ⟨124, false, (157582377/195312500)⟩, ⟨245, false, (337057454329/500000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨19, false, (21915792873/55000000000)⟩, ⟨15, false, (579806575569/1000000000000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (290041/500000)⟩, ⟨349, true, (2676143724201/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨346, true, (36677016253/200000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (104699533943/200000000000)⟩, ⟨245, true, (3693615181/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (96284351593/500000000000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 20, 22, 23, 24, 25, 26, 32, 34, 36, 37, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 68, 69, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 88, 89, 90, 94, 95, 97, 100, 102, 103, 104, 105, 106] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [64, 15, 46], ⟨15, true, (70571/250000)⟩⟩, ⟨.polynomial 30, [15, 60, 12], ⟨239, true, (207477/500000)⟩⟩, ⟨.polynomial 31, [11, 62, 10], ⟨247, true, (102321/250000)⟩⟩, ⟨.polynomial 32, [12, 62, 10], ⟨249, true, (451571/1000000)⟩⟩, ⟨.polynomial 33, [9, 22, 50], ⟨125, true, (427467/1000000)⟩⟩, ⟨.polynomial 34, [22, 8, 46], ⟨139, true, (435673/1000000)⟩⟩, ⟨.polynomial 35, [12, 53, 52], ⟨145, true, (170207/500000)⟩⟩, ⟨.polynomial 36, [54, 11, 48], ⟨149, true, (4057/12500)⟩⟩]
def state4 : List Endpoint := [⟨149, true, (4057/12500)⟩, ⟨145, true, (170207/500000)⟩, ⟨139, true, (435673/1000000)⟩, ⟨125, true, (427467/1000000)⟩, ⟨249, true, (451571/1000000)⟩, ⟨247, true, (102321/250000)⟩, ⟨239, true, (207477/500000)⟩, ⟨15, true, (70571/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [50, 42], ⟨69, true, (85163/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [48, 59, 19, 29, 11, 66, 2], ⟨456, true, (239463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [49, 60, 20, 30, 10, 62, 2], ⟨469, true, (36261/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [47, 0, 2, 77, 83, 30, 9], ⟨236, true, (134821/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [48, 1, 3, 78, 47, 35, 57], ⟨156, false, (491597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [45, 63, 26, 1, 10, 67, 60], ⟨467, true, (23241/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [46, 64, 27, 2, 10, 66, 6], ⟨469, true, (59139/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [44, 1, 75, 24, 84, 16, 30], ⟨16, true, (137587/1000000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (137587/1000000)⟩, ⟨469, true, (59139/200000)⟩, ⟨467, true, (23241/125000)⟩, ⟨156, false, (491597/1000000)⟩, ⟨236, true, (134821/1000000)⟩, ⟨469, true, (36261/125000)⟩, ⟨456, true, (239463/1000000)⟩, ⟨69, true, (85163/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 4,5, false⟩, [43, 57, 74, 34, 78, 9, 64], ⟨457, true, (170103/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [40, 63, 64, 0, 88, 87, 86], ⟨27, true, (30813/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [41, 64, 65, 1, 56, 55], ⟨47, false, (573833/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [42, 65, 66, 2, 20, 18], ⟨17, true, (481/4000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [43, 66, 67, 3, 51, 50], ⟨247, false, (64659/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [44, 67, 68, 4, 82, 16], ⟨127, true, (81091/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [45, 68, 69, 5, 79, 47], ⟨357, false, (262071/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [46, 69, 70, 6, 78, 35, 73], ⟨367, true, (67833/500000)⟩⟩]
def state6 : List Endpoint := [⟨367, true, (67833/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨127, true, (81091/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨17, true, (481/4000)⟩, ⟨47, false, (573833/1000000)⟩, ⟨27, true, (30813/250000)⟩, ⟨457, true, (170103/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [47, 70, 71, 7, 72, 46], ⟨479, false, (158467/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [46, 65, 66, 68, 18, 15, 73], ⟨457, true, (9461/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, false⟩, [47, 66, 67, 69, 18, 11], ⟨479, true, (151521/1000000)⟩⟩, ⟨.polynomial 0, [93, 92, 17], ⟨45, true, (425463/1000000)⟩⟩, ⟨.polynomial 38, [94, 12, 44], ⟨14, true, (56719/125000)⟩⟩, ⟨.polynomial 1, [95, 20, 14], ⟨49, true, (559021/1000000)⟩⟩, ⟨.polynomial 39, [94, 10, 76], ⟨15, true, (49/160)⟩⟩, ⟨.polynomial 40, [19, 44, 81], ⟨123, true, (178059/500000)⟩⟩]
def state7 : List Endpoint := [⟨123, true, (178059/500000)⟩, ⟨15, true, (49/160)⟩, ⟨49, true, (559021/1000000)⟩, ⟨14, true, (56719/125000)⟩, ⟨45, true, (425463/1000000)⟩, ⟨479, true, (151521/1000000)⟩, ⟨457, true, (9461/50000)⟩, ⟨479, false, (158467/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨123, true, (178059/500000)⟩, ⟨15, true, (49/160)⟩, ⟨49, true, (559021/1000000)⟩, ⟨14, true, (56719/125000)⟩, ⟨45, true, (425463/1000000)⟩, ⟨479, true, (151521/1000000)⟩, ⟨457, true, (9461/50000)⟩, ⟨479, false, (158467/500000)⟩, ⟨367, true, (67833/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨127, true, (81091/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨47, false, (573833/1000000)⟩, ⟨27, true, (30813/250000)⟩, ⟨16, true, (137587/1000000)⟩, ⟨469, true, (59139/200000)⟩, ⟨467, true, (23241/125000)⟩, ⟨156, false, (491597/1000000)⟩, ⟨236, true, (134821/1000000)⟩, ⟨69, true, (85163/500000)⟩, ⟨139, true, (435673/1000000)⟩, ⟨257, true, (17793/100000)⟩, ⟨246, true, (145081/1000000)⟩, ⟨137, true, (88237/500000)⟩, ⟨169, false, (16750607931/44000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨345, false, (209959/500000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨19, false, (21915792873/55000000000)⟩, ⟨15, false, (579806575569/1000000000000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (290041/500000)⟩, ⟨349, true, (2676143724201/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨346, true, (36677016253/200000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (104699533943/200000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 23, 26, 37, 41, 49, 53, 54, 55, 56, 58, 60, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [18, 56, 8], ⟨237, true, (363487/1000000)⟩⟩, ⟨.polynomial 42, [23, 57, 17], ⟨247, true, (424009/1000000)⟩⟩, ⟨.polynomial 43, [24, 57, 17], ⟨249, true, (33361/62500)⟩⟩, ⟨.polynomial 44, [24, 13, 45], ⟨125, true, (54139/125000)⟩⟩, ⟨.polynomial 45, [14, 58, 42], ⟨129, true, (174091/500000)⟩⟩, ⟨.polynomial 2, [11, 48, 47], ⟨145, true, (18761/50000)⟩⟩, ⟨.polynomial 3, [49, 11, 44], ⟨149, true, (337521/1000000)⟩⟩, ⟨.polynomial 46, [10, 49, 8, 50, 33], ⟨17, true, (64807/500000)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (64807/500000)⟩, ⟨149, true, (337521/1000000)⟩, ⟨145, true, (18761/50000)⟩, ⟨129, true, (174091/500000)⟩, ⟨125, true, (54139/125000)⟩, ⟨249, true, (33361/62500)⟩, ⟨247, true, (424009/1000000)⟩, ⟨237, true, (363487/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 6, [65, 50, 4, 51, 34], ⟨127, true, (20393/125000)⟩⟩, ⟨.polynomial 8, [61, 48, 55, 2, 36], ⟨146, true, (115557/500000)⟩⟩, ⟨.polynomial 47, [0, 48, 53, 49, 35], ⟨167, true, (93929/1000000)⟩⟩, ⟨.polynomial 11, [8, 51, 65, 55, 18], ⟨259, true, (91959/500000)⟩⟩, ⟨.polynomial 48, [56, 49, 27, 52, 19], ⟨569, true, (114057/1000000)⟩⟩, ⟨.polynomial 12, [21, 78, 69, 75, 12, 74, 25], ⟨236, true, (29717/200000)⟩⟩, ⟨.polynomial 13, [53, 79, 69, 17, 9, 75, 48], ⟨126, true, (157533/1000000)⟩⟩, ⟨.polynomial 15, [61, 17, 54, 77, 35, 76, 50], ⟨369, true, (128097/500000)⟩⟩]
def state9 : List Endpoint := [⟨369, true, (128097/500000)⟩, ⟨126, true, (157533/1000000)⟩, ⟨236, true, (29717/200000)⟩, ⟨569, true, (114057/1000000)⟩, ⟨259, true, (91959/500000)⟩, ⟨167, true, (93929/1000000)⟩, ⟨146, true, (115557/500000)⟩, ⟨127, true, (20393/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [78, 72, 67, 29, 77, 15, 27], ⟨36, true, (130981/1000000)⟩⟩, ⟨.polynomial 17, [82, 63, 78, 17, 80, 69, 53], ⟨246, true, (157451/1000000)⟩⟩, ⟨.polynomial 19, [0, 41, 74, 70, 16, 64, 48], ⟨467, true, (94617/500000)⟩⟩, ⟨.polynomial 22, [59, 76, 73, 13, 7, 62, 44], ⟨257, true, (199349/1000000)⟩⟩, ⟨.polynomial 50, [18, 61, 74, 14, 17, 62, 49], ⟨479, true, (163501/1000000)⟩⟩, ⟨.polynomial 51, [29, 62, 58, 68, 5, 63, 38], ⟨379, true, (183871/1000000)⟩⟩, ⟨.polynomial 52, [16, 59, 64, 37, 65, 9, 46], ⟨457, true, (2397/12500)⟩⟩, ⟨.polynomial 53, [6, 42, 7], ⟨39, true, (557501/1000000)⟩⟩]
def state10 : List Endpoint := [⟨39, true, (557501/1000000)⟩, ⟨457, true, (2397/12500)⟩, ⟨379, true, (183871/1000000)⟩, ⟨479, true, (163501/1000000)⟩, ⟨257, true, (199349/1000000)⟩, ⟨467, true, (94617/500000)⟩, ⟨246, true, (157451/1000000)⟩, ⟨36, true, (130981/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 27, [85, 38, 14], ⟨14, true, (461701/1000000)⟩⟩, ⟨.polynomial 29, [84, 17, 67], ⟨15, true, (157807/500000)⟩⟩, ⟨.polynomial 54, [12, 82, 34], ⟨237, true, (377251/1000000)⟩⟩, ⟨.polynomial 30, [13, 82, 11], ⟨239, true, (497779/1000000)⟩⟩, ⟨.polynomial 55, [10, 13, 18], ⟨124, true, (273049/500000)⟩⟩, ⟨.polynomial 31, [11, 85, 10], ⟨247, true, (87937/200000)⟩⟩, ⟨.polynomial 32, [12, 85, 45], ⟨249, true, (273073/500000)⟩⟩, ⟨.polynomial 33, [11, 22, 73], ⟨125, true, (455493/1000000)⟩⟩]
def state11 : List Endpoint := [⟨125, true, (455493/1000000)⟩, ⟨249, true, (273073/500000)⟩, ⟨247, true, (87937/200000)⟩, ⟨124, true, (273049/500000)⟩, ⟨239, true, (497779/1000000)⟩, ⟨237, true, (377251/1000000)⟩, ⟨15, true, (157807/500000)⟩, ⟨14, true, (461701/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 34, [55, 10, 70], ⟨139, true, (90669/200000)⟩⟩, ⟨.polynomial 35, [10, 76, 75], ⟨145, true, (2361/6250)⟩⟩, ⟨.polynomial 36, [77, 13, 72], ⟨149, true, (349501/1000000)⟩⟩, ⟨.polynomial 56, [24, 73, 72], ⟨169, true, (279929/1000000)⟩⟩, ⟨.polynomial 37, [0, 68], ⟨69, true, (170893/1000000)⟩⟩, ⟨.polynomial 57, [10, 48], ⟨234, true, (17351/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [74, 84, 52, 21, 42, 91, 4], ⟨456, true, (126647/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [75, 85, 53, 22, 41, 87, 4], ⟨469, true, (317923/1000000)⟩⟩]
def state12 : List Endpoint := [⟨469, true, (317923/1000000)⟩, ⟨456, true, (126647/500000)⟩, ⟨234, true, (17351/125000)⟩, ⟨69, true, (170893/1000000)⟩, ⟨169, true, (279929/1000000)⟩, ⟨149, true, (349501/1000000)⟩, ⟨145, true, (2361/6250)⟩, ⟨139, true, (90669/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨469, true, (317923/1000000)⟩, ⟨456, true, (126647/500000)⟩, ⟨234, true, (17351/125000)⟩, ⟨69, true, (170893/1000000)⟩, ⟨169, true, (279929/1000000)⟩, ⟨149, true, (349501/1000000)⟩, ⟨145, true, (2361/6250)⟩, ⟨139, true, (90669/200000)⟩, ⟨125, true, (455493/1000000)⟩, ⟨249, true, (273073/500000)⟩, ⟨247, true, (87937/200000)⟩, ⟨124, true, (273049/500000)⟩, ⟨239, true, (497779/1000000)⟩, ⟨15, true, (157807/500000)⟩, ⟨14, true, (461701/1000000)⟩, ⟨39, true, (557501/1000000)⟩, ⟨457, true, (2397/12500)⟩, ⟨479, true, (163501/1000000)⟩, ⟨257, true, (199349/1000000)⟩, ⟨246, true, (157451/1000000)⟩, ⟨369, true, (128097/500000)⟩, ⟨126, true, (157533/1000000)⟩, ⟨259, true, (91959/500000)⟩, ⟨146, true, (115557/500000)⟩, ⟨17, true, (64807/500000)⟩, ⟨479, false, (158467/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨47, false, (573833/1000000)⟩, ⟨137, true, (88237/500000)⟩, ⟨169, false, (16750607931/44000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨345, false, (209959/500000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨19, false, (21915792873/55000000000)⟩, ⟨15, false, (579806575569/1000000000000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (290041/500000)⟩, ⟨349, true, (2676143724201/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨346, true, (36677016253/200000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 22, 24, 25, 28, 30, 32, 47, 49, 51, 52, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [40, 0, 3, 65, 66, 15], ⟨36, true, (133799/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [41, 1, 4, 66, 71, 3, 13], ⟨236, true, (75801/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [42, 2, 5, 67, 41, 34, 48], ⟨156, false, (122893/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [39, 54, 24, 1, 13, 58, 51], ⟨467, true, (200407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [40, 55, 25, 2, 13, 57, 9], ⟨469, true, (63957/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [32, 1, 66, 24, 73, 19, 29], ⟨16, true, (77473/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [33, 2, 67, 25, 28, 55, 51], ⟨569, true, (121179/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [39, 54, 55, 23, 21, 20], ⟨17, true, (132567/1000000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (132567/1000000)⟩, ⟨569, true, (121179/1000000)⟩, ⟨16, true, (77473/500000)⟩, ⟨469, true, (63957/200000)⟩, ⟨467, true, (200407/1000000)⟩, ⟨156, false, (122893/250000)⟩, ⟨236, true, (75801/500000)⟩, ⟨36, true, (133799/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [40, 55, 56, 24, 19, 16], ⟨127, true, (2669/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [40, 53, 26, 57, 65, 60, 29], ⟨367, true, (34923/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,6, false⟩, [41, 54, 27, 58, 33, 14], ⟨167, true, (941/10000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [41, 54, 55, 0, 17, 12, 60], ⟨457, true, (100861/500000)⟩⟩, ⟨.polynomial 58, [11, 15, 32], ⟨39, true, (280443/500000)⟩⟩, ⟨.polynomial 0, [78, 77, 14], ⟨45, true, (219647/500000)⟩⟩, ⟨.polynomial 38, [79, 8, 37], ⟨14, true, (23953/50000)⟩⟩, ⟨.polynomial 1, [80, 18, 10], ⟨49, true, (291839/500000)⟩⟩]
def state14 : List Endpoint := [⟨49, true, (291839/500000)⟩, ⟨14, true, (23953/50000)⟩, ⟨45, true, (219647/500000)⟩, ⟨39, true, (280443/500000)⟩, ⟨457, true, (100861/500000)⟩, ⟨167, true, (941/10000)⟩, ⟨367, true, (34923/250000)⟩, ⟨127, true, (2669/15625)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [79, 8, 63], ⟨15, true, (318567/1000000)⟩⟩, ⟨.polynomial 40, [15, 38, 68], ⟨123, true, (80427/200000)⟩⟩, ⟨.polynomial 41, [16, 79, 8], ⟨237, true, (192147/500000)⟩⟩, ⟨.polynomial 42, [38, 80, 15], ⟨247, true, (225429/500000)⟩⟩, ⟨.polynomial 43, [39, 80, 15], ⟨249, true, (142559/250000)⟩⟩, ⟨.polynomial 44, [39, 12, 68], ⟨125, true, (92633/200000)⟩⟩, ⟨.polynomial 45, [13, 81, 66], ⟨129, true, (22301/62500)⟩⟩, ⟨.polynomial 2, [11, 71, 70], ⟨145, true, (193861/500000)⟩⟩]
def state15 : List Endpoint := [⟨145, true, (193861/500000)⟩, ⟨129, true, (22301/62500)⟩, ⟨125, true, (92633/200000)⟩, ⟨249, true, (142559/250000)⟩, ⟨247, true, (225429/500000)⟩, ⟨237, true, (192147/500000)⟩, ⟨123, true, (80427/200000)⟩, ⟨15, true, (318567/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 59, [13, 68, 67], ⟨169, true, (2801/10000)⟩⟩, ⟨.polynomial 60, [91, 28, 12, 90, 65], ⟨36, true, (26841/200000)⟩⟩, ⟨.polynomial 46, [11, 73, 9, 74, 58], ⟨17, true, (136031/1000000)⟩⟩, ⟨.polynomial 6, [38, 74, 5, 75, 59], ⟨127, true, (43031/250000)⟩⟩, ⟨.polynomial 8, [85, 3, 79, 33, 61], ⟨146, true, (233471/1000000)⟩⟩, ⟨.polynomial 47, [0, 73, 77, 4, 60], ⟨167, true, (18913/200000)⟩⟩, ⟨.polynomial 11, [9, 75, 89, 79, 55], ⟨259, true, (194617/1000000)⟩⟩, ⟨.polynomial 12, [21, 100, 92, 97, 12, 96, 59], ⟨236, true, (38289/250000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (38289/250000)⟩, ⟨259, true, (194617/1000000)⟩, ⟨167, true, (18913/200000)⟩, ⟨146, true, (233471/1000000)⟩, ⟨127, true, (43031/250000)⟩, ⟨17, true, (136031/1000000)⟩, ⟨36, true, (26841/200000)⟩, ⟨169, true, (2801/10000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨236, true, (38289/250000)⟩, ⟨259, true, (194617/1000000)⟩, ⟨167, true, (18913/200000)⟩, ⟨146, true, (233471/1000000)⟩, ⟨127, true, (43031/250000)⟩, ⟨17, true, (136031/1000000)⟩, ⟨36, true, (26841/200000)⟩, ⟨169, true, (2801/10000)⟩, ⟨145, true, (193861/500000)⟩, ⟨129, true, (22301/62500)⟩, ⟨249, true, (142559/250000)⟩, ⟨247, true, (225429/500000)⟩, ⟨123, true, (80427/200000)⟩, ⟨49, true, (291839/500000)⟩, ⟨14, true, (23953/50000)⟩, ⟨45, true, (219647/500000)⟩, ⟨367, true, (34923/250000)⟩, ⟨569, true, (121179/1000000)⟩, ⟨16, true, (77473/500000)⟩, ⟨469, true, (63957/200000)⟩, ⟨467, true, (200407/1000000)⟩, ⟨156, false, (122893/250000)⟩, ⟨69, true, (170893/1000000)⟩, ⟨139, true, (90669/200000)⟩, ⟨124, true, (273049/500000)⟩, ⟨479, false, (158467/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨137, true, (88237/500000)⟩, ⟨169, false, (16750607931/44000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨345, false, (209959/500000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨19, false, (21915792873/55000000000)⟩, ⟨15, false, (579806575569/1000000000000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (290041/500000)⟩, ⟨349, true, (2676143724201/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨346, true, (36677016253/200000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 22, 25, 26, 27, 28, 29, 35, 39, 43, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 13, [7, 68, 59, 14, 9, 64, 39], ⟨126, true, (161843/1000000)⟩⟩, ⟨.polynomial 15, [51, 14, 8, 66, 24, 65, 41], ⟨369, true, (262363/1000000)⟩⟩, ⟨.polynomial 17, [70, 52, 66, 14, 68, 58, 43], ⟨246, true, (5151/31250)⟩⟩, ⟨.polynomial 22, [47, 27, 61, 11, 4, 50, 33], ⟨257, true, (207783/1000000)⟩⟩, ⟨.polynomial 61, [46, 12, 48, 7, 21, 51, 34], ⟨567, true, (27339/200000)⟩⟩, ⟨.polynomial 50, [16, 50, 63, 13, 15, 51, 39], ⟨479, true, (108/625)⟩⟩, ⟨.polynomial 51, [22, 51, 48, 57, 4, 52, 27], ⟨379, true, (185809/1000000)⟩⟩, ⟨.polynomial 52, [15, 49, 53, 26, 54, 24, 36], ⟨457, true, (202439/1000000)⟩⟩]
def state17 : List Endpoint := [⟨457, true, (202439/1000000)⟩, ⟨379, true, (185809/1000000)⟩, ⟨479, true, (108/625)⟩, ⟨567, true, (27339/200000)⟩, ⟨257, true, (207783/1000000)⟩, ⟨246, true, (5151/31250)⟩, ⟨369, true, (262363/1000000)⟩, ⟨126, true, (161843/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [14, 30, 6], ⟨39, true, (567461/1000000)⟩⟩, ⟨.polynomial 27, [73, 27, 12], ⟨14, true, (481417/1000000)⟩⟩, ⟨.polynomial 29, [72, 15, 56], ⟨15, true, (322031/1000000)⟩⟩, ⟨.polynomial 54, [11, 71, 27], ⟨237, true, (48231/125000)⟩⟩, ⟨.polynomial 30, [12, 71, 10], ⟨239, true, (508519/1000000)⟩⟩, ⟨.polynomial 55, [10, 12, 16], ⟨124, true, (280073/500000)⟩⟩, ⟨.polynomial 31, [11, 74, 34], ⟨247, true, (458239/1000000)⟩⟩, ⟨.polynomial 32, [12, 74, 34], ⟨249, true, (577617/1000000)⟩⟩]
def state18 : List Endpoint := [⟨249, true, (577617/1000000)⟩, ⟨247, true, (458239/1000000)⟩, ⟨124, true, (280073/500000)⟩, ⟨239, true, (508519/1000000)⟩, ⟨237, true, (48231/125000)⟩, ⟨15, true, (322031/1000000)⟩, ⟨14, true, (481417/1000000)⟩, ⟨39, true, (567461/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 33, [12, 20, 62], ⟨125, true, (472907/1000000)⟩⟩, ⟨.polynomial 34, [45, 10, 60], ⟨139, true, (455283/1000000)⟩⟩, ⟨.polynomial 35, [10, 65, 64], ⟨145, true, (388439/1000000)⟩⟩, ⟨.polynomial 36, [66, 13, 62], ⟨149, true, (897/2500)⟩⟩, ⟨.polynomial 62, [66, 15, 22], ⟨156, true, (16213/50000)⟩⟩, ⟨.polynomial 56, [23, 64, 63], ⟨169, true, (56113/200000)⟩⟩, ⟨.polynomial 37, [0, 59], ⟨69, true, (85641/500000)⟩⟩, ⟨.polynomial 57, [11, 50], ⟨234, true, (141971/1000000)⟩⟩]
def state19 : List Endpoint := [⟨234, true, (141971/1000000)⟩, ⟨69, true, (85641/500000)⟩, ⟨169, true, (56113/200000)⟩, ⟨156, true, (16213/50000)⟩, ⟨149, true, (897/2500)⟩, ⟨145, true, (388439/1000000)⟩, ⟨139, true, (455283/1000000)⟩, ⟨125, true, (472907/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [65, 74, 42, 30, 39, 81, 5], ⟨456, true, (259181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [66, 75, 43, 31, 38, 77, 5], ⟨469, true, (324621/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [65, 0, 3, 90, 91, 17], ⟨36, true, (27029/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,3, false⟩, [66, 1, 4, 91, 96, 3, 14], ⟨236, true, (15361/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [67, 2, 5, 92, 66, 59, 73], ⟨156, false, (98311/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [64, 79, 28, 1, 14, 83, 76], ⟨467, true, (204803/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 80, 29, 2, 14, 82, 10], ⟨469, true, (1024/3125)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [58, 1, 91, 28, 98, 21, 36], ⟨16, true, (39959/250000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (39959/250000)⟩, ⟨469, true, (1024/3125)⟩, ⟨467, true, (204803/1000000)⟩, ⟨156, false, (98311/200000)⟩, ⟨236, true, (15361/100000)⟩, ⟨36, true, (27029/200000)⟩, ⟨469, true, (324621/1000000)⟩, ⟨456, true, (259181/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨16, true, (39959/250000)⟩, ⟨469, true, (1024/3125)⟩, ⟨467, true, (204803/1000000)⟩, ⟨156, false, (98311/200000)⟩, ⟨236, true, (15361/100000)⟩, ⟨36, true, (27029/200000)⟩, ⟨456, true, (259181/1000000)⟩, ⟨69, true, (85641/500000)⟩, ⟨156, true, (16213/50000)⟩, ⟨149, true, (897/2500)⟩, ⟨145, true, (388439/1000000)⟩, ⟨139, true, (455283/1000000)⟩, ⟨125, true, (472907/1000000)⟩, ⟨124, true, (280073/500000)⟩, ⟨15, true, (322031/1000000)⟩, ⟨14, true, (481417/1000000)⟩, ⟨457, true, (202439/1000000)⟩, ⟨479, true, (108/625)⟩, ⟨567, true, (27339/200000)⟩, ⟨257, true, (207783/1000000)⟩, ⟨246, true, (5151/31250)⟩, ⟨369, true, (262363/1000000)⟩, ⟨126, true, (161843/1000000)⟩, ⟨259, true, (194617/1000000)⟩, ⟨146, true, (233471/1000000)⟩, ⟨479, false, (158467/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨137, true, (88237/500000)⟩, ⟨169, false, (16750607931/44000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨345, false, (209959/500000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨19, false, (21915792873/55000000000)⟩, ⟨15, false, (579806575569/1000000000000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (290041/500000)⟩, ⟨349, true, (2676143724201/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨346, true, (36677016253/200000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 15, 18, 21, 22, 24, 26, 27, 28, 29, 30, 31, 33, 35, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [27, 2, 60, 20, 23, 48, 44], ⟨569, true, (62593/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [32, 47, 48, 17, 16, 15], ⟨17, true, (137023/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [33, 48, 49, 18, 15, 14], ⟨127, true, (176181/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [34, 49, 50, 19, 27, 11], ⟨167, true, (47559/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [34, 47, 21, 51, 59, 54, 25], ⟨367, true, (35207/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [34, 47, 48, 1, 15, 11, 53], ⟨457, true, (25721/125000)⟩⟩, ⟨.polynomial 58, [11, 13, 27], ⟨39, true, (56879/100000)⟩⟩, ⟨.polynomial 0, [71, 70, 13], ⟨45, true, (445181/1000000)⟩⟩]
def state21 : List Endpoint := [⟨45, true, (445181/1000000)⟩, ⟨39, true, (56879/100000)⟩, ⟨457, true, (25721/125000)⟩, ⟨367, true, (35207/250000)⟩, ⟨167, true, (47559/500000)⟩, ⟨127, true, (176181/1000000)⟩, ⟨17, true, (137023/1000000)⟩, ⟨569, true, (62593/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 38, [72, 8, 32], ⟨14, true, (486307/1000000)⟩⟩, ⟨.polynomial 1, [73, 16, 10], ⟨49, true, (295981/500000)⟩⟩, ⟨.polynomial 39, [72, 8, 56], ⟨15, true, (323023/1000000)⟩⟩, ⟨.polynomial 40, [15, 33, 61], ⟨123, true, (408453/1000000)⟩⟩, ⟨.polynomial 63, [16, 71, 33], ⟨239, true, (508973/1000000)⟩⟩, ⟨.polynomial 42, [33, 73, 15], ⟨247, true, (92527/200000)⟩⟩, ⟨.polynomial 43, [34, 73, 15], ⟨249, true, (73189/125000)⟩⟩, ⟨.polynomial 44, [34, 12, 61], ⟨125, true, (119241/250000)⟩⟩]
def state22 : List Endpoint := [⟨125, true, (119241/250000)⟩, ⟨249, true, (73189/125000)⟩, ⟨247, true, (92527/200000)⟩, ⟨239, true, (508973/1000000)⟩, ⟨123, true, (408453/1000000)⟩, ⟨15, true, (323023/1000000)⟩, ⟨49, true, (295981/500000)⟩, ⟨14, true, (486307/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 45, [13, 74, 59], ⟨129, true, (362181/1000000)⟩⟩, ⟨.polynomial 2, [11, 64, 63], ⟨145, true, (48971/125000)⟩⟩, ⟨.polynomial 64, [64, 36, 14], ⟨156, true, (324813/1000000)⟩⟩, ⟨.polynomial 59, [15, 62, 61], ⟨169, true, (140559/500000)⟩⟩, ⟨.polynomial 60, [85, 27, 13, 84, 59], ⟨36, true, (27061/200000)⟩⟩, ⟨.polynomial 46, [12, 67, 10, 68, 52], ⟨17, true, (138027/1000000)⟩⟩, ⟨.polynomial 6, [35, 68, 6, 69, 53], ⟨127, true, (176873/1000000)⟩⟩, ⟨.polynomial 8, [79, 3, 73, 32, 55], ⟨146, true, (23541/100000)⟩⟩]
def state23 : List Endpoint := [⟨146, true, (23541/100000)⟩, ⟨127, true, (176873/1000000)⟩, ⟨17, true, (138027/1000000)⟩, ⟨36, true, (27061/200000)⟩, ⟨169, true, (140559/500000)⟩, ⟨156, true, (324813/1000000)⟩, ⟨145, true, (48971/125000)⟩, ⟨129, true, (362181/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [0, 70, 71, 5, 55], ⟨167, true, (95543/1000000)⟩⟩, ⟨.polynomial 11, [10, 69, 83, 73, 50], ⟨259, true, (1991/10000)⟩⟩, ⟨.polynomial 66, [47, 94, 85, 91, 13, 90, 65], ⟨236, true, (15521/100000)⟩⟩, ⟨.polynomial 13, [7, 95, 86, 18, 10, 91, 66], ⟨126, true, (163579/1000000)⟩⟩, ⟨.polynomial 15, [78, 18, 8, 93, 39, 92, 68], ⟨369, true, (33023/125000)⟩⟩, ⟨.polynomial 17, [97, 79, 93, 17, 95, 85, 70], ⟨246, true, (33169/200000)⟩⟩, ⟨.polynomial 22, [74, 43, 88, 12, 4, 77, 60], ⟨257, true, (10597/50000)⟩⟩, ⟨.polynomial 61, [73, 13, 75, 7, 30, 78, 61], ⟨567, true, (27707/200000)⟩⟩]
def state24 : List Endpoint := [⟨567, true, (27707/200000)⟩, ⟨257, true, (10597/50000)⟩, ⟨246, true, (33169/200000)⟩, ⟨369, true, (33023/125000)⟩, ⟨126, true, (163579/1000000)⟩, ⟨236, true, (15521/100000)⟩, ⟨259, true, (1991/10000)⟩, ⟨167, true, (95543/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨567, true, (27707/200000)⟩, ⟨257, true, (10597/50000)⟩, ⟨246, true, (33169/200000)⟩, ⟨369, true, (33023/125000)⟩, ⟨126, true, (163579/1000000)⟩, ⟨236, true, (15521/100000)⟩, ⟨259, true, (1991/10000)⟩, ⟨167, true, (95543/1000000)⟩, ⟨146, true, (23541/100000)⟩, ⟨127, true, (176873/1000000)⟩, ⟨17, true, (138027/1000000)⟩, ⟨36, true, (27061/200000)⟩, ⟨145, true, (48971/125000)⟩, ⟨249, true, (73189/125000)⟩, ⟨247, true, (92527/200000)⟩, ⟨45, true, (445181/1000000)⟩, ⟨367, true, (35207/250000)⟩, ⟨569, true, (62593/500000)⟩, ⟨16, true, (39959/250000)⟩, ⟨469, true, (1024/3125)⟩, ⟨467, true, (204803/1000000)⟩, ⟨156, false, (98311/200000)⟩, ⟨69, true, (85641/500000)⟩, ⟨479, false, (158467/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨137, true, (88237/500000)⟩, ⟨169, false, (16750607931/44000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨345, false, (209959/500000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨19, false, (21915792873/55000000000)⟩, ⟨15, false, (579806575569/1000000000000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (290041/500000)⟩, ⟨349, true, (2676143724201/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨346, true, (36677016253/200000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 18, 24, 27, 31, 32, 33, 34, 35, 39, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 50, [14, 43, 56, 12, 13, 44, 32], ⟨479, true, (88307/500000)⟩⟩, ⟨.polynomial 51, [17, 44, 41, 50, 4, 45, 22], ⟨379, true, (1491/8000)⟩⟩, ⟨.polynomial 52, [14, 42, 46, 21, 47, 19, 29], ⟨457, true, (41267/200000)⟩⟩, ⟨.polynomial 53, [14, 25, 6], ⟨39, true, (570771/1000000)⟩⟩, ⟨.polynomial 27, [66, 22, 12], ⟨14, true, (244123/500000)⟩⟩, ⟨.polynomial 29, [65, 15, 49], ⟨15, true, (324027/1000000)⟩⟩, ⟨.polynomial 67, [11, 10, 54], ⟨123, true, (411789/1000000)⟩⟩, ⟨.polynomial 30, [12, 64, 10], ⟨239, true, (256197/500000)⟩⟩]
def state25 : List Endpoint := [⟨239, true, (256197/500000)⟩, ⟨123, true, (411789/1000000)⟩, ⟨15, true, (324027/1000000)⟩, ⟨14, true, (244123/500000)⟩, ⟨39, true, (570771/1000000)⟩, ⟨457, true, (41267/200000)⟩, ⟨379, true, (1491/8000)⟩, ⟨479, true, (88307/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 55, [10, 12, 16], ⟨124, true, (282417/500000)⟩⟩, ⟨.polynomial 31, [11, 67, 29], ⟨247, true, (14489/31250)⟩⟩, ⟨.polynomial 32, [12, 67, 29], ⟨249, true, (23461/40000)⟩⟩, ⟨.polynomial 33, [12, 20, 55], ⟨125, true, (481813/1000000)⟩⟩, ⟨.polynomial 34, [38, 10, 53], ⟨139, true, (455849/1000000)⟩⟩, ⟨.polynomial 35, [10, 58, 57], ⟨145, true, (78467/200000)⟩⟩, ⟨.polynomial 36, [59, 13, 55], ⟨149, true, (181307/500000)⟩⟩, ⟨.polynomial 62, [59, 15, 22], ⟨156, true, (163539/500000)⟩⟩]
def state26 : List Endpoint := [⟨156, true, (163539/500000)⟩, ⟨149, true, (181307/500000)⟩, ⟨145, true, (78467/200000)⟩, ⟨139, true, (455849/1000000)⟩, ⟨125, true, (481813/1000000)⟩, ⟨249, true, (23461/40000)⟩, ⟨247, true, (14489/31250)⟩, ⟨124, true, (282417/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 56, [23, 57, 56], ⟨169, true, (281543/1000000)⟩⟩, ⟨.polynomial 37, [0, 52], ⟨69, true, (171879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [57, 66, 36, 29, 33, 73, 4], ⟨456, true, (261463/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [56, 38, 1, 81, 82, 15], ⟨36, true, (4243/31250)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [57, 39, 2, 82, 56, 49, 63], ⟨156, false, (61441/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [54, 69, 25, 26, 11, 73, 66], ⟨467, true, (103121/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 70, 26, 27, 11, 72, 7], ⟨469, true, (165227/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [48, 1, 81, 25, 88, 18, 33], ⟨16, true, (161397/1000000)⟩⟩]
def state27 : List Endpoint := [⟨16, true, (161397/1000000)⟩, ⟨469, true, (165227/500000)⟩, ⟨467, true, (103121/500000)⟩, ⟨156, false, (61441/125000)⟩, ⟨36, true, (4243/31250)⟩, ⟨456, true, (261463/1000000)⟩, ⟨69, true, (171879/1000000)⟩, ⟨169, true, (281543/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [49, 2, 82, 26, 30, 70, 66], ⟨569, true, (63421/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [54, 69, 70, 22, 20, 19], ⟨17, true, (138529/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [55, 70, 71, 23, 17, 14], ⟨127, true, (357/2000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [56, 71, 72, 24, 35, 11], ⟨167, true, (95929/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [56, 69, 27, 73, 81, 76, 31], ⟨367, true, (141163/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [56, 69, 70, 1, 15, 10, 75], ⟨457, true, (103639/500000)⟩⟩, ⟨.polynomial 58, [10, 12, 33], ⟨39, true, (571839/1000000)⟩⟩, ⟨.polynomial 0, [93, 92, 12], ⟨45, true, (447463/1000000)⟩⟩]
def state28 : List Endpoint := [⟨45, true, (447463/1000000)⟩, ⟨39, true, (571839/1000000)⟩, ⟨457, true, (103639/500000)⟩, ⟨367, true, (141163/1000000)⟩, ⟨167, true, (95929/1000000)⟩, ⟨127, true, (357/2000)⟩, ⟨17, true, (138529/1000000)⟩, ⟨569, true, (63421/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨45, true, (447463/1000000)⟩, ⟨39, true, (571839/1000000)⟩, ⟨457, true, (103639/500000)⟩, ⟨367, true, (141163/1000000)⟩, ⟨167, true, (95929/1000000)⟩, ⟨127, true, (357/2000)⟩, ⟨17, true, (138529/1000000)⟩, ⟨569, true, (63421/500000)⟩, ⟨16, true, (161397/1000000)⟩, ⟨469, true, (165227/500000)⟩, ⟨467, true, (103121/500000)⟩, ⟨156, false, (61441/125000)⟩, ⟨69, true, (171879/1000000)⟩, ⟨149, true, (181307/500000)⟩, ⟨139, true, (455849/1000000)⟩, ⟨124, true, (282417/500000)⟩, ⟨239, true, (256197/500000)⟩, ⟨123, true, (411789/1000000)⟩, ⟨567, true, (27707/200000)⟩, ⟨257, true, (10597/50000)⟩, ⟨246, true, (33169/200000)⟩, ⟨369, true, (33023/125000)⟩, ⟨146, true, (23541/100000)⟩, ⟨479, false, (158467/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨137, true, (88237/500000)⟩, ⟨169, false, (16750607931/44000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨345, false, (209959/500000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨19, false, (21915792873/55000000000)⟩, ⟨15, false, (579806575569/1000000000000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (290041/500000)⟩, ⟨349, true, (2676143724201/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨346, true, (36677016253/200000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 19, 23, 24, 25, 32, 33, 34, 35, 40, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 38, [61, 8, 22], ⟨14, true, (489807/1000000)⟩⟩, ⟨.polynomial 1, [62, 13, 10], ⟨49, true, (595333/1000000)⟩⟩, ⟨.polynomial 39, [62, 8, 46], ⟨15, true, (324529/1000000)⟩⟩, ⟨.polynomial 42, [23, 61, 13], ⟨247, true, (465087/1000000)⟩⟩, ⟨.polynomial 43, [24, 61, 13], ⟨249, true, (589299/1000000)⟩⟩, ⟨.polynomial 44, [24, 10, 49], ⟨125, true, (6043/12500)⟩⟩, ⟨.polynomial 45, [11, 62, 47], ⟨129, true, (729/2000)⟩⟩, ⟨.polynomial 2, [9, 52, 51], ⟨145, true, (196639/500000)⟩⟩]
def state29 : List Endpoint := [⟨145, true, (196639/500000)⟩, ⟨129, true, (729/2000)⟩, ⟨125, true, (6043/12500)⟩, ⟨249, true, (589299/1000000)⟩, ⟨247, true, (465087/1000000)⟩, ⟨15, true, (324529/1000000)⟩, ⟨49, true, (595333/1000000)⟩, ⟨14, true, (489807/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 64, [52, 26, 12], ⟨156, true, (40933/125000)⟩⟩, ⟨.polynomial 59, [13, 50, 49], ⟨169, true, (281929/1000000)⟩⟩, ⟨.polynomial 60, [72, 22, 11, 71, 47], ⟨36, true, (4247/31250)⟩⟩, ⟨.polynomial 46, [10, 55, 8, 56, 40], ⟨17, true, (434/3125)⟩⟩, ⟨.polynomial 6, [27, 56, 6, 57, 41], ⟨127, true, (178777/1000000)⟩⟩, ⟨.polynomial 8, [67, 3, 61, 26, 43], ⟨146, true, (236467/1000000)⟩⟩, ⟨.polynomial 65, [0, 58, 59, 5, 43], ⟨167, true, (3847/40000)⟩⟩, ⟨.polynomial 11, [10, 57, 71, 61, 38], ⟨259, true, (200211/1000000)⟩⟩]
def state30 : List Endpoint := [⟨259, true, (200211/1000000)⟩, ⟨167, true, (3847/40000)⟩, ⟨146, true, (236467/1000000)⟩, ⟨127, true, (178777/1000000)⟩, ⟨17, true, (434/3125)⟩, ⟨36, true, (4247/31250)⟩, ⟨169, true, (281929/1000000)⟩, ⟨156, true, (40933/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 66, [37, 81, 73, 78, 32, 77, 53], ⟨236, true, (7801/50000)⟩⟩, ⟨.polynomial 13, [7, 82, 74, 16, 10, 78, 54], ⟨126, true, (32891/200000)⟩⟩, ⟨.polynomial 15, [66, 16, 8, 80, 32, 79, 56], ⟨369, true, (265069/1000000)⟩⟩, ⟨.polynomial 17, [84, 67, 80, 36, 82, 73, 58], ⟨246, true, (8319/50000)⟩⟩, ⟨.polynomial 22, [62, 35, 76, 12, 4, 65, 48], ⟨257, true, (106643/500000)⟩⟩, ⟨.polynomial 61, [61, 13, 63, 7, 28, 66, 49], ⟨567, true, (139313/1000000)⟩⟩, ⟨.polynomial 50, [18, 65, 78, 14, 17, 66, 54], ⟨479, true, (35513/200000)⟩⟩, ⟨.polynomial 51, [26, 66, 63, 72, 4, 67, 34], ⟨379, true, (23327/125000)⟩⟩]
def state31 : List Endpoint := [⟨379, true, (23327/125000)⟩, ⟨479, true, (35513/200000)⟩, ⟨567, true, (139313/1000000)⟩, ⟨257, true, (106643/500000)⟩, ⟨246, true, (8319/50000)⟩, ⟨369, true, (265069/1000000)⟩, ⟨126, true, (32891/200000)⟩, ⟨236, true, (7801/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 52, [16, 64, 68, 33, 69, 31, 51], ⟨457, true, (103893/500000)⟩⟩, ⟨.polynomial 53, [14, 37, 6], ⟨39, true, (143213/250000)⟩⟩, ⟨.polynomial 27, [87, 34, 12], ⟨14, true, (30679/62500)⟩⟩, ⟨.polynomial 29, [87, 15, 71], ⟨15, true, (4061/12500)⟩⟩, ⟨.polynomial 67, [11, 10, 76], ⟨123, true, (16539/40000)⟩⟩, ⟨.polynomial 30, [12, 86, 10], ⟨239, true, (514089/1000000)⟩⟩, ⟨.polynomial 55, [10, 12, 16], ⟨124, true, (283651/500000)⟩⟩, ⟨.polynomial 31, [11, 89, 41], ⟨247, true, (232811/500000)⟩⟩]
def state32 : List Endpoint := [⟨247, true, (232811/500000)⟩, ⟨124, true, (283651/500000)⟩, ⟨239, true, (514089/1000000)⟩, ⟨123, true, (16539/40000)⟩, ⟨15, true, (4061/12500)⟩, ⟨14, true, (30679/62500)⟩, ⟨39, true, (143213/250000)⟩, ⟨457, true, (103893/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 32, [12, 89, 41], ⟨249, true, (294917/500000)⟩⟩, ⟨.polynomial 33, [12, 20, 77], ⟨125, true, (485063/1000000)⟩⟩, ⟨.polynomial 34, [60, 10, 75], ⟨139, true, (45609/100000)⟩⟩, ⟨.polynomial 35, [10, 80, 79], ⟨145, true, (196893/500000)⟩⟩, ⟨.polynomial 36, [81, 13, 77], ⟨149, true, (72713/200000)⟩⟩, ⟨.polynomial 62, [81, 15, 22], ⟨156, true, (41061/125000)⟩⟩, ⟨.polynomial 56, [23, 79, 78], ⟨169, true, (11287/40000)⟩⟩, ⟨.polynomial 37, [0, 74], ⟨69, true, (21533/125000)⟩⟩]
def state33 : List Endpoint := [⟨69, true, (21533/125000)⟩, ⟨169, true, (11287/40000)⟩, ⟨156, true, (41061/125000)⟩, ⟨149, true, (72713/200000)⟩, ⟨145, true, (196893/500000)⟩, ⟨139, true, (45609/100000)⟩, ⟨125, true, (485063/1000000)⟩, ⟨249, true, (294917/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨69, true, (21533/125000)⟩, ⟨156, true, (41061/125000)⟩, ⟨149, true, (72713/200000)⟩, ⟨145, true, (196893/500000)⟩, ⟨139, true, (45609/100000)⟩, ⟨125, true, (485063/1000000)⟩, ⟨249, true, (294917/500000)⟩, ⟨247, true, (232811/500000)⟩, ⟨124, true, (283651/500000)⟩, ⟨239, true, (514089/1000000)⟩, ⟨123, true, (16539/40000)⟩, ⟨15, true, (4061/12500)⟩, ⟨14, true, (30679/62500)⟩, ⟨39, true, (143213/250000)⟩, ⟨457, true, (103893/500000)⟩, ⟨479, true, (35513/200000)⟩, ⟨567, true, (139313/1000000)⟩, ⟨257, true, (106643/500000)⟩, ⟨246, true, (8319/50000)⟩, ⟨369, true, (265069/1000000)⟩, ⟨126, true, (32891/200000)⟩, ⟨236, true, (7801/50000)⟩, ⟨259, true, (200211/1000000)⟩, ⟨146, true, (236467/1000000)⟩, ⟨17, true, (434/3125)⟩, ⟨36, true, (4247/31250)⟩, ⟨45, true, (447463/1000000)⟩, ⟨16, true, (161397/1000000)⟩, ⟨469, true, (165227/500000)⟩, ⟨479, false, (158467/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨137, true, (88237/500000)⟩, ⟨169, false, (16750607931/44000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨345, false, (209959/500000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨19, false, (21915792873/55000000000)⟩, ⟨15, false, (579806575569/1000000000000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (290041/500000)⟩, ⟨349, true, (2676143724201/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨346, true, (36677016253/200000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 40, 48, 49, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [45, 54, 27, 25, 26, 61, 3], ⟨456, true, (262407/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [44, 29, 1, 68, 69, 14], ⟨36, true, (8511/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [45, 30, 2, 69, 44, 37, 51], ⟨156, false, (491511/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [42, 57, 23, 24, 10, 61, 54], ⟨467, true, (206847/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [43, 58, 24, 25, 10, 60, 6], ⟨469, true, (331409/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [36, 1, 69, 23, 75, 17, 29], ⟨16, true, (162031/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [37, 2, 70, 24, 28, 58, 54], ⟨569, true, (127297/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [42, 57, 58, 21, 19, 18], ⟨17, true, (1739/12500)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (1739/12500)⟩, ⟨569, true, (127297/1000000)⟩, ⟨16, true, (162031/1000000)⟩, ⟨469, true, (331409/1000000)⟩, ⟨467, true, (206847/1000000)⟩, ⟨156, false, (491511/1000000)⟩, ⟨36, true, (8511/62500)⟩, ⟨456, true, (262407/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [43, 58, 59, 22, 16, 13], ⟨127, true, (7179/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [44, 59, 60, 23, 32, 10], ⟨167, true, (1927/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [44, 57, 25, 61, 69, 64, 29], ⟨367, true, (70663/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [44, 57, 58, 1, 14, 10, 63], ⟨457, true, (207863/1000000)⟩⟩, ⟨.polynomial 58, [10, 12, 31], ⟨39, true, (573509/1000000)⟩⟩, ⟨.polynomial 38, [80, 7, 36], ⟨14, true, (245749/500000)⟩⟩, ⟨.polynomial 1, [81, 14, 9], ⟨49, true, (596673/1000000)⟩⟩, ⟨.polynomial 39, [81, 7, 65], ⟨15, true, (1016/3125)⟩⟩]
def state35 : List Endpoint := [⟨15, true, (1016/3125)⟩, ⟨49, true, (596673/1000000)⟩, ⟨14, true, (245749/500000)⟩, ⟨39, true, (573509/1000000)⟩, ⟨457, true, (207863/1000000)⟩, ⟨367, true, (70663/500000)⟩, ⟨167, true, (1927/20000)⟩, ⟨127, true, (7179/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 42, [34, 80, 12], ⟨247, true, (466227/1000000)⟩⟩, ⟨.polynomial 43, [35, 80, 12], ⟨249, true, (590789/1000000)⟩⟩, ⟨.polynomial 44, [35, 9, 68], ⟨125, true, (485761/1000000)⟩⟩, ⟨.polynomial 45, [10, 81, 66], ⟨129, true, (14619/40000)⟩⟩, ⟨.polynomial 2, [8, 71, 70], ⟨145, true, (393863/1000000)⟩⟩, ⟨.polynomial 64, [71, 37, 11], ⟨156, true, (328663/1000000)⟩⟩, ⟨.polynomial 59, [12, 69, 68], ⟨169, true, (5647/20000)⟩⟩, ⟨.polynomial 60, [91, 23, 10, 90, 66], ⟨36, true, (27251/200000)⟩⟩]
def state36 : List Endpoint := [⟨36, true, (27251/200000)⟩, ⟨169, true, (5647/20000)⟩, ⟨156, true, (328663/1000000)⟩, ⟨145, true, (393863/1000000)⟩, ⟨129, true, (14619/40000)⟩, ⟨125, true, (485761/1000000)⟩, ⟨249, true, (590789/1000000)⟩, ⟨247, true, (466227/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 46, [10, 74, 8, 75, 59], ⟨17, true, (13927/100000)⟩⟩, ⟨.polynomial 6, [33, 75, 6, 76, 60], ⟨127, true, (89797/500000)⟩⟩, ⟨.polynomial 8, [86, 3, 80, 28, 62], ⟨146, true, (59219/250000)⟩⟩, ⟨.polynomial 65, [0, 77, 78, 5, 62], ⟨167, true, (96449/1000000)⟩⟩, ⟨.polynomial 11, [10, 76, 90, 80, 57], ⟨259, true, (25081/125000)⟩⟩, ⟨.polynomial 66, [48, 100, 92, 97, 38, 96, 72], ⟨236, true, (78209/500000)⟩⟩, ⟨.polynomial 13, [7, 101, 93, 16, 10, 97, 73], ⟨126, true, (164867/1000000)⟩⟩, ⟨.polynomial 15, [85, 16, 8, 99, 35, 98, 75], ⟨369, true, (132733/500000)⟩⟩]
def state37 : List Endpoint := [⟨369, true, (132733/500000)⟩, ⟨126, true, (164867/1000000)⟩, ⟨236, true, (78209/500000)⟩, ⟨259, true, (25081/125000)⟩, ⟨167, true, (96449/1000000)⟩, ⟨146, true, (59219/250000)⟩, ⟨127, true, (89797/500000)⟩, ⟨17, true, (13927/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨369, true, (132733/500000)⟩, ⟨126, true, (164867/1000000)⟩, ⟨236, true, (78209/500000)⟩, ⟨259, true, (25081/125000)⟩, ⟨167, true, (96449/1000000)⟩, ⟨146, true, (59219/250000)⟩, ⟨127, true, (89797/500000)⟩, ⟨17, true, (13927/100000)⟩, ⟨36, true, (27251/200000)⟩, ⟨145, true, (393863/1000000)⟩, ⟨249, true, (590789/1000000)⟩, ⟨247, true, (466227/1000000)⟩, ⟨367, true, (70663/500000)⟩, ⟨569, true, (127297/1000000)⟩, ⟨16, true, (162031/1000000)⟩, ⟨469, true, (331409/1000000)⟩, ⟨467, true, (206847/1000000)⟩, ⟨156, false, (491511/1000000)⟩, ⟨69, true, (21533/125000)⟩, ⟨124, true, (283651/500000)⟩, ⟨123, true, (16539/40000)⟩, ⟨479, false, (158467/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨137, true, (88237/500000)⟩, ⟨169, false, (16750607931/44000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨345, false, (209959/500000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨19, false, (21915792873/55000000000)⟩, ⟨15, false, (579806575569/1000000000000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (290041/500000)⟩, ⟨349, true, (2676143724201/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨346, true, (36677016253/200000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 15, 21, 25, 26, 27, 28, 29, 32, 40, 42, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 17, [63, 46, 59, 20, 61, 52, 37], ⟨246, true, (166651/1000000)⟩⟩, ⟨.polynomial 22, [41, 20, 55, 10, 4, 44, 27], ⟨257, true, (26741/125000)⟩⟩, ⟨.polynomial 61, [40, 11, 42, 7, 15, 45, 28], ⟨567, true, (139579/1000000)⟩⟩, ⟨.polynomial 50, [14, 44, 57, 12, 13, 45, 33], ⟨479, true, (177959/1000000)⟩⟩, ⟨.polynomial 51, [16, 45, 42, 51, 4, 46, 21], ⟨379, true, (23341/125000)⟩⟩, ⟨.polynomial 52, [14, 43, 47, 20, 48, 18, 30], ⟨457, true, (208273/1000000)⟩⟩, ⟨.polynomial 53, [14, 24, 6], ⟨39, true, (114797/200000)⟩⟩, ⟨.polynomial 27, [66, 21, 12], ⟨14, true, (491907/1000000)⟩⟩]
def state38 : List Endpoint := [⟨14, true, (491907/1000000)⟩, ⟨39, true, (114797/200000)⟩, ⟨457, true, (208273/1000000)⟩, ⟨379, true, (23341/125000)⟩, ⟨479, true, (177959/1000000)⟩, ⟨567, true, (139579/1000000)⟩, ⟨257, true, (26741/125000)⟩, ⟨246, true, (166651/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 29, [66, 15, 50], ⟨15, true, (32527/100000)⟩⟩, ⟨.polynomial 67, [11, 10, 55], ⟨123, true, (82857/200000)⟩⟩, ⟨.polynomial 30, [12, 65, 10], ⟨239, true, (128721/250000)⟩⟩, ⟨.polynomial 55, [10, 12, 16], ⟨124, true, (284197/500000)⟩⟩, ⟨.polynomial 31, [11, 68, 28], ⟨247, true, (233249/500000)⟩⟩, ⟨.polynomial 32, [12, 68, 28], ⟨249, true, (29553/50000)⟩⟩, ⟨.polynomial 33, [12, 20, 56], ⟨125, true, (243261/500000)⟩⟩, ⟨.polynomial 34, [39, 10, 54], ⟨139, true, (228101/500000)⟩⟩]
def state39 : List Endpoint := [⟨139, true, (228101/500000)⟩, ⟨125, true, (243261/500000)⟩, ⟨249, true, (29553/50000)⟩, ⟨247, true, (233249/500000)⟩, ⟨124, true, (284197/500000)⟩, ⟨239, true, (128721/250000)⟩, ⟨123, true, (82857/200000)⟩, ⟨15, true, (32527/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 35, [10, 59, 58], ⟨145, true, (394273/1000000)⟩⟩, ⟨.polynomial 36, [60, 13, 56], ⟨149, true, (363959/1000000)⟩⟩, ⟨.polynomial 62, [60, 15, 22], ⟨156, true, (82257/250000)⟩⟩, ⟨.polynomial 56, [23, 58, 57], ⟨169, true, (282449/1000000)⟩⟩, ⟨.polynomial 37, [0, 53], ⟨69, true, (10777/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [56, 36, 0, 80, 81, 14], ⟨36, true, (68189/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [57, 37, 1, 81, 56, 49, 63], ⟨156, false, (30719/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [54, 69, 24, 25, 10, 73, 66], ⟨467, true, (207123/1000000)⟩⟩]
def state40 : List Endpoint := [⟨467, true, (207123/1000000)⟩, ⟨156, false, (30719/62500)⟩, ⟨36, true, (68189/500000)⟩, ⟨69, true, (10777/62500)⟩, ⟨169, true, (282449/1000000)⟩, ⟨156, true, (82257/250000)⟩, ⟨149, true, (363959/1000000)⟩, ⟨145, true, (394273/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 70, 25, 26, 10, 72, 6], ⟨469, true, (82949/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [48, 1, 81, 24, 87, 17, 32], ⟨16, true, (1623/10000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [49, 2, 82, 25, 29, 70, 66], ⟨569, true, (127483/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [54, 69, 70, 21, 19, 18], ⟨17, true, (27873/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [55, 70, 71, 22, 16, 13], ⟨127, true, (17991/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [56, 71, 72, 23, 34, 10], ⟨167, true, (1508/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [56, 69, 26, 73, 81, 76, 30], ⟨367, true, (141399/1000000)⟩⟩, ⟨.polynomial 58, [9, 10, 31], ⟨39, true, (143569/250000)⟩⟩]
def state41 : List Endpoint := [⟨39, true, (143569/250000)⟩, ⟨367, true, (141399/1000000)⟩, ⟨167, true, (1508/15625)⟩, ⟨127, true, (17991/100000)⟩, ⟨17, true, (27873/200000)⟩, ⟨569, true, (127483/1000000)⟩, ⟨16, true, (1623/10000)⟩, ⟨469, true, (82949/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 38, [91, 6, 37], ⟨14, true, (30761/62500)⟩⟩, ⟨.polynomial 1, [92, 12, 8], ⟨49, true, (149307/250000)⟩⟩, ⟨.polynomial 39, [92, 6, 76], ⟨15, true, (65073/200000)⟩⟩, ⟨.polynomial 42, [34, 91, 11], ⟨247, true, (233387/500000)⟩⟩, ⟨.polynomial 43, [35, 91, 11], ⟨249, true, (591447/1000000)⟩⟩, ⟨.polynomial 44, [35, 8, 79], ⟨125, true, (243419/500000)⟩⟩, ⟨.polynomial 45, [9, 92, 77], ⟨129, true, (36591/100000)⟩⟩, ⟨.polynomial 64, [81, 36, 9], ⟨156, true, (329091/1000000)⟩⟩]
def state42 : List Endpoint := [⟨156, true, (329091/1000000)⟩, ⟨129, true, (36591/100000)⟩, ⟨125, true, (243419/500000)⟩, ⟨249, true, (591447/1000000)⟩, ⟨247, true, (233387/500000)⟩, ⟨15, true, (65073/200000)⟩, ⟨49, true, (149307/250000)⟩, ⟨14, true, (30761/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨156, true, (329091/1000000)⟩, ⟨129, true, (36591/100000)⟩, ⟨125, true, (243419/500000)⟩, ⟨249, true, (591447/1000000)⟩, ⟨247, true, (233387/500000)⟩, ⟨15, true, (65073/200000)⟩, ⟨49, true, (149307/250000)⟩, ⟨14, true, (30761/62500)⟩, ⟨39, true, (143569/250000)⟩, ⟨367, true, (141399/1000000)⟩, ⟨167, true, (1508/15625)⟩, ⟨569, true, (127483/1000000)⟩, ⟨16, true, (1623/10000)⟩, ⟨469, true, (82949/250000)⟩, ⟨467, true, (207123/1000000)⟩, ⟨156, false, (30719/62500)⟩, ⟨69, true, (10777/62500)⟩, ⟨149, true, (363959/1000000)⟩, ⟨145, true, (394273/1000000)⟩, ⟨139, true, (228101/500000)⟩, ⟨124, true, (284197/500000)⟩, ⟨239, true, (128721/250000)⟩, ⟨123, true, (82857/200000)⟩, ⟨369, true, (132733/500000)⟩, ⟨479, false, (158467/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨137, true, (88237/500000)⟩, ⟨169, false, (16750607931/44000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨345, false, (209959/500000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨19, false, (21915792873/55000000000)⟩, ⟨15, false, (579806575569/1000000000000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (290041/500000)⟩, ⟨349, true, (2676143724201/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨346, true, (36677016253/200000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 22, 23, 24, 28, 29, 30, 40, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 59, [10, 42, 41], ⟨169, true, (17657/62500)⟩⟩, ⟨.polynomial 60, [64, 17, 9, 63, 39], ⟨36, true, (136413/1000000)⟩⟩, ⟨.polynomial 46, [9, 47, 7, 48, 32], ⟨17, true, (139427/1000000)⟩⟩, ⟨.polynomial 6, [23, 48, 5, 49, 33], ⟨127, true, (44991/250000)⟩⟩, ⟨.polynomial 8, [59, 3, 53, 21, 35], ⟨146, true, (237037/1000000)⟩⟩, ⟨.polynomial 65, [0, 50, 51, 5, 35], ⟨167, true, (1931/20000)⟩⟩, ⟨.polynomial 11, [9, 49, 63, 53, 30], ⟨259, true, (200841/1000000)⟩⟩, ⟨.polynomial 66, [30, 73, 65, 70, 28, 69, 45], ⟨236, true, (156601/1000000)⟩⟩]
def state43 : List Endpoint := [⟨236, true, (156601/1000000)⟩, ⟨259, true, (200841/1000000)⟩, ⟨167, true, (1931/20000)⟩, ⟨146, true, (237037/1000000)⟩, ⟨127, true, (44991/250000)⟩, ⟨17, true, (139427/1000000)⟩, ⟨36, true, (136413/1000000)⟩, ⟨169, true, (17657/62500)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 13, [7, 74, 66, 15, 9, 70, 46], ⟨126, true, (41259/250000)⟩⟩, ⟨.polynomial 15, [58, 15, 8, 72, 28, 71, 48], ⟨369, true, (265627/1000000)⟩⟩, ⟨.polynomial 17, [76, 59, 72, 32, 74, 65, 50], ⟨246, true, (166781/1000000)⟩⟩, ⟨.polynomial 22, [54, 31, 68, 29, 4, 57, 40], ⟨257, true, (1339/6250)⟩⟩, ⟨.polynomial 61, [53, 30, 55, 7, 23, 58, 41], ⟨567, true, (139719/1000000)⟩⟩, ⟨.polynomial 50, [17, 57, 70, 31, 16, 58, 46], ⟨479, true, (178157/1000000)⟩⟩, ⟨.polynomial 51, [23, 58, 55, 64, 4, 59, 29], ⟨379, true, (7471/40000)⟩⟩, ⟨.polynomial 52, [33, 56, 60, 28, 61, 26, 43], ⟨457, true, (208513/1000000)⟩⟩]
def state44 : List Endpoint := [⟨457, true, (208513/1000000)⟩, ⟨379, true, (7471/40000)⟩, ⟨479, true, (178157/1000000)⟩, ⟨567, true, (139719/1000000)⟩, ⟨257, true, (1339/6250)⟩, ⟨246, true, (166781/1000000)⟩, ⟨369, true, (265627/1000000)⟩, ⟨126, true, (41259/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 53, [14, 32, 6], ⟨39, true, (71809/125000)⟩⟩, ⟨.polynomial 27, [79, 29, 12], ⟨14, true, (492337/1000000)⟩⟩, ⟨.polynomial 29, [79, 15, 63], ⟨15, true, (325427/1000000)⟩⟩, ⟨.polynomial 67, [11, 10, 68], ⟨123, true, (414637/1000000)⟩⟩, ⟨.polynomial 30, [12, 78, 10], ⟨239, true, (128807/250000)⟩⟩, ⟨.polynomial 55, [10, 12, 16], ⟨124, true, (284427/500000)⟩⟩, ⟨.polynomial 31, [11, 81, 36], ⟨247, true, (58363/125000)⟩⟩, ⟨.polynomial 32, [12, 81, 36], ⟨249, true, (591577/1000000)⟩⟩]
def state45 : List Endpoint := [⟨249, true, (591577/1000000)⟩, ⟨247, true, (58363/125000)⟩, ⟨124, true, (284427/500000)⟩, ⟨239, true, (128807/250000)⟩, ⟨123, true, (414637/1000000)⟩, ⟨15, true, (325427/1000000)⟩, ⟨14, true, (492337/1000000)⟩, ⟨39, true, (71809/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 33, [12, 20, 69], ⟨125, true, (121801/250000)⟩⟩, ⟨.polynomial 34, [52, 10, 67], ⟨139, true, (456249/1000000)⟩⟩, ⟨.polynomial 35, [10, 72, 71], ⟨145, true, (394513/1000000)⟩⟩, ⟨.polynomial 36, [73, 13, 69], ⟨149, true, (364157/1000000)⟩⟩, ⟨.polynomial 62, [73, 15, 22], ⟨156, true, (329269/1000000)⟩⟩, ⟨.polynomial 56, [23, 71, 70], ⟨169, true, (5651/20000)⟩⟩, ⟨.polynomial 37, [0, 66], ⟨69, true, (172493/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [69, 44, 0, 93, 94, 14], ⟨36, true, (6823/50000)⟩⟩]
def state46 : List Endpoint := [⟨36, true, (6823/50000)⟩, ⟨69, true, (172493/1000000)⟩, ⟨169, true, (5651/20000)⟩, ⟨156, true, (329269/1000000)⟩, ⟨149, true, (364157/1000000)⟩, ⟨145, true, (394513/1000000)⟩, ⟨139, true, (456249/1000000)⟩, ⟨125, true, (121801/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [70, 45, 1, 94, 69, 62, 76], ⟨156, false, (491501/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [67, 82, 24, 25, 10, 86, 79], ⟨467, true, (51811/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [68, 83, 25, 26, 10, 85, 6], ⟨469, true, (33197/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [61, 1, 94, 24, 100, 17, 32], ⟨16, true, (40603/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [62, 2, 95, 25, 29, 83, 79], ⟨569, true, (25513/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [67, 82, 83, 21, 19, 18], ⟨17, true, (27893/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [68, 83, 84, 22, 16, 13], ⟨127, true, (36021/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [69, 84, 85, 23, 34, 10], ⟨167, true, (4829/50000)⟩⟩]
def state47 : List Endpoint := [⟨167, true, (4829/50000)⟩, ⟨127, true, (36021/200000)⟩, ⟨17, true, (27893/200000)⟩, ⟨569, true, (25513/200000)⟩, ⟨16, true, (40603/250000)⟩, ⟨469, true, (33197/100000)⟩, ⟨467, true, (51811/250000)⟩, ⟨156, false, (491501/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨167, true, (4829/50000)⟩, ⟨127, true, (36021/200000)⟩, ⟨17, true, (27893/200000)⟩, ⟨569, true, (25513/200000)⟩, ⟨16, true, (40603/250000)⟩, ⟨469, true, (33197/100000)⟩, ⟨467, true, (51811/250000)⟩, ⟨156, false, (491501/1000000)⟩, ⟨36, true, (6823/50000)⟩, ⟨69, true, (172493/1000000)⟩, ⟨149, true, (364157/1000000)⟩, ⟨145, true, (394513/1000000)⟩, ⟨139, true, (456249/1000000)⟩, ⟨124, true, (284427/500000)⟩, ⟨239, true, (128807/250000)⟩, ⟨123, true, (414637/1000000)⟩, ⟨479, true, (178157/1000000)⟩, ⟨567, true, (139719/1000000)⟩, ⟨257, true, (1339/6250)⟩, ⟨246, true, (166781/1000000)⟩, ⟨369, true, (265627/1000000)⟩, ⟨146, true, (237037/1000000)⟩, ⟨479, false, (158467/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨137, true, (88237/500000)⟩, ⟨169, false, (16750607931/44000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨345, false, (209959/500000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨19, false, (21915792873/55000000000)⟩, ⟨15, false, (579806575569/1000000000000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (290041/500000)⟩, ⟨349, true, (2676143724201/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨346, true, (36677016253/200000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 18, 19, 20, 26, 27, 28, 29, 30, 35, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [27, 40, 16, 44, 52, 47, 20], ⟨367, true, (141429/1000000)⟩⟩, ⟨.polynomial 58, [9, 10, 21], ⟨39, true, (28729/50000)⟩⟩, ⟨.polynomial 38, [62, 6, 23], ⟨14, true, (492449/1000000)⟩⟩, ⟨.polynomial 1, [63, 12, 8], ⟨49, true, (597463/1000000)⟩⟩, ⟨.polynomial 39, [63, 6, 47], ⟨15, true, (65093/200000)⟩⟩, ⟨.polynomial 42, [24, 62, 11], ⟨247, true, (18681/40000)⟩⟩, ⟨.polynomial 43, [25, 62, 11], ⟨249, true, (591751/1000000)⟩⟩, ⟨.polynomial 44, [25, 8, 50], ⟨125, true, (97469/200000)⟩⟩]
def state48 : List Endpoint := [⟨125, true, (97469/200000)⟩, ⟨249, true, (591751/1000000)⟩, ⟨247, true, (18681/40000)⟩, ⟨15, true, (65093/200000)⟩, ⟨49, true, (597463/1000000)⟩, ⟨14, true, (492449/1000000)⟩, ⟨39, true, (28729/50000)⟩, ⟨367, true, (141429/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 45, [9, 63, 48], ⟨129, true, (73221/200000)⟩⟩, ⟨.polynomial 64, [52, 26, 9], ⟨156, true, (329299/1000000)⟩⟩, ⟨.polynomial 59, [10, 50, 49], ⟨169, true, (14129/50000)⟩⟩, ⟨.polynomial 60, [72, 20, 9, 71, 47], ⟨36, true, (136473/1000000)⟩⟩, ⟨.polynomial 46, [9, 55, 7, 56, 40], ⟨17, true, (139491/1000000)⟩⟩, ⟨.polynomial 6, [26, 56, 5, 57, 41], ⟨127, true, (180129/1000000)⟩⟩, ⟨.polynomial 8, [67, 3, 61, 24, 43], ⟨146, true, (237109/1000000)⟩⟩, ⟨.polynomial 65, [0, 58, 59, 5, 43], ⟨167, true, (48299/500000)⟩⟩]
def state49 : List Endpoint := [⟨167, true, (48299/500000)⟩, ⟨146, true, (237109/1000000)⟩, ⟨127, true, (180129/1000000)⟩, ⟨17, true, (139491/1000000)⟩, ⟨36, true, (136473/1000000)⟩, ⟨169, true, (14129/50000)⟩, ⟨156, true, (329299/1000000)⟩, ⟨129, true, (73221/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 11, [9, 57, 71, 61, 38], ⟨259, true, (20093/100000)⟩⟩, ⟨.polynomial 66, [37, 81, 73, 78, 31, 77, 53], ⟨236, true, (78339/500000)⟩⟩, ⟨.polynomial 13, [7, 82, 74, 15, 9, 78, 54], ⟨126, true, (165107/1000000)⟩⟩, ⟨.polynomial 15, [66, 15, 8, 80, 31, 79, 56], ⟨369, true, (53139/200000)⟩⟩, ⟨.polynomial 17, [84, 67, 80, 35, 82, 73, 58], ⟨246, true, (166837/1000000)⟩⟩, ⟨.polynomial 22, [62, 34, 76, 32, 4, 65, 48], ⟨257, true, (107193/500000)⟩⟩, ⟨.polynomial 61, [61, 33, 63, 7, 25, 66, 49], ⟨567, true, (139791/1000000)⟩⟩, ⟨.polynomial 50, [17, 65, 78, 34, 16, 66, 54], ⟨479, true, (35651/200000)⟩⟩]
def state50 : List Endpoint := [⟨479, true, (35651/200000)⟩, ⟨567, true, (139791/1000000)⟩, ⟨257, true, (107193/500000)⟩, ⟨246, true, (166837/1000000)⟩, ⟨369, true, (53139/200000)⟩, ⟨126, true, (165107/1000000)⟩, ⟨236, true, (78339/500000)⟩, ⟨259, true, (20093/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 51, [23, 66, 63, 72, 4, 67, 31], ⟨379, true, (37359/200000)⟩⟩, ⟨.polynomial 52, [36, 64, 68, 30, 69, 28, 51], ⟨457, true, (41727/200000)⟩⟩, ⟨.polynomial 53, [14, 35, 6], ⟨39, true, (574661/1000000)⟩⟩, ⟨.polynomial 27, [87, 31, 12], ⟨14, true, (492521/1000000)⟩⟩, ⟨.polynomial 29, [87, 15, 71], ⟨15, true, (325491/1000000)⟩⟩, ⟨.polynomial 67, [11, 10, 76], ⟨123, true, (82957/200000)⟩⟩, ⟨.polynomial 30, [12, 86, 10], ⟨239, true, (515373/1000000)⟩⟩, ⟨.polynomial 55, [10, 12, 16], ⟨124, true, (569053/1000000)⟩⟩]
def state51 : List Endpoint := [⟨124, true, (569053/1000000)⟩, ⟨239, true, (515373/1000000)⟩, ⟨123, true, (82957/200000)⟩, ⟨15, true, (325491/1000000)⟩, ⟨14, true, (492521/1000000)⟩, ⟨39, true, (574661/1000000)⟩, ⟨457, true, (41727/200000)⟩, ⟨379, true, (37359/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨124, true, (569053/1000000)⟩, ⟨239, true, (515373/1000000)⟩, ⟨123, true, (82957/200000)⟩, ⟨15, true, (325491/1000000)⟩, ⟨14, true, (492521/1000000)⟩, ⟨39, true, (574661/1000000)⟩, ⟨457, true, (41727/200000)⟩, ⟨379, true, (37359/200000)⟩, ⟨479, true, (35651/200000)⟩, ⟨567, true, (139791/1000000)⟩, ⟨257, true, (107193/500000)⟩, ⟨246, true, (166837/1000000)⟩, ⟨369, true, (53139/200000)⟩, ⟨126, true, (165107/1000000)⟩, ⟨236, true, (78339/500000)⟩, ⟨259, true, (20093/100000)⟩, ⟨167, true, (48299/500000)⟩, ⟨146, true, (237109/1000000)⟩, ⟨127, true, (180129/1000000)⟩, ⟨17, true, (139491/1000000)⟩, ⟨469, true, (33197/100000)⟩, ⟨467, true, (51811/250000)⟩, ⟨479, false, (158467/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨137, true, (88237/500000)⟩, ⟨169, false, (16750607931/44000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨345, false, (209959/500000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨19, false, (21915792873/55000000000)⟩, ⟨15, false, (579806575569/1000000000000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (290041/500000)⟩, ⟨349, true, (2676143724201/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨346, true, (36677016253/200000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 37, 38, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 31, [11, 57, 21], ⟨247, true, (467081/1000000)⟩⟩, ⟨.polynomial 32, [12, 57, 21], ⟨249, true, (591807/1000000)⟩⟩, ⟨.polynomial 33, [12, 20, 45], ⟨125, true, (97503/200000)⟩⟩, ⟨.polynomial 34, [28, 10, 43], ⟨139, true, (456269/1000000)⟩⟩, ⟨.polynomial 35, [10, 48, 47], ⟨145, true, (78927/200000)⟩⟩, ⟨.polynomial 36, [49, 13, 45], ⟨149, true, (72851/200000)⟩⟩, ⟨.polynomial 62, [49, 15, 22], ⟨156, true, (329389/1000000)⟩⟩, ⟨.polynomial 56, [23, 47, 46], ⟨169, true, (141299/500000)⟩⟩]
def state52 : List Endpoint := [⟨169, true, (141299/500000)⟩, ⟨156, true, (329389/1000000)⟩, ⟨149, true, (72851/200000)⟩, ⟨145, true, (78927/200000)⟩, ⟨139, true, (456269/1000000)⟩, ⟨125, true, (97503/200000)⟩, ⟨249, true, (591807/1000000)⟩, ⟨247, true, (467081/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 37, [0, 42], ⟨69, true, (172523/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [45, 29, 0, 69, 70, 14], ⟨36, true, (27299/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [46, 30, 1, 70, 45, 38, 52], ⟨156, false, (983/2000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [43, 58, 24, 25, 10, 62, 55], ⟨467, true, (41459/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [44, 59, 25, 26, 10, 61, 6], ⟨469, true, (6641/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [37, 1, 70, 24, 76, 17, 32], ⟨16, true, (162459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [38, 2, 71, 25, 29, 59, 55], ⟨569, true, (63801/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [43, 58, 59, 21, 19, 18], ⟨17, true, (139507/1000000)⟩⟩]
def state53 : List Endpoint := [⟨17, true, (139507/1000000)⟩, ⟨569, true, (63801/500000)⟩, ⟨16, true, (162459/1000000)⟩, ⟨469, true, (6641/20000)⟩, ⟨467, true, (41459/200000)⟩, ⟨156, false, (983/2000)⟩, ⟨36, true, (27299/200000)⟩, ⟨69, true, (172523/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [44, 59, 60, 22, 16, 13], ⟨127, true, (5631/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [45, 60, 61, 23, 34, 10], ⟨167, true, (96613/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [45, 58, 26, 62, 70, 65, 30], ⟨367, true, (141441/1000000)⟩⟩, ⟨.polynomial 58, [9, 10, 31], ⟨39, true, (574713/1000000)⟩⟩, ⟨.polynomial 38, [80, 6, 37], ⟨14, true, (61571/125000)⟩⟩, ⟨.polynomial 1, [81, 12, 8], ⟨49, true, (597573/1000000)⟩⟩, ⟨.polynomial 39, [81, 6, 65], ⟨15, true, (325507/1000000)⟩⟩, ⟨.polynomial 42, [34, 80, 11], ⟨247, true, (116783/250000)⟩⟩]
def state54 : List Endpoint := [⟨247, true, (116783/250000)⟩, ⟨15, true, (325507/1000000)⟩, ⟨49, true, (597573/1000000)⟩, ⟨14, true, (61571/125000)⟩, ⟨39, true, (574713/1000000)⟩, ⟨367, true, (141441/1000000)⟩, ⟨167, true, (96613/1000000)⟩, ⟨127, true, (5631/31250)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 43, [35, 80, 11], ⟨249, true, (591887/1000000)⟩⟩, ⟨.polynomial 44, [35, 8, 68], ⟨125, true, (243789/500000)⟩⟩, ⟨.polynomial 45, [9, 81, 66], ⟨129, true, (22887/62500)⟩⟩, ⟨.polynomial 64, [70, 36, 9], ⟨156, true, (82351/250000)⟩⟩, ⟨.polynomial 59, [10, 68, 67], ⟨169, true, (282613/1000000)⟩⟩, ⟨.polynomial 60, [90, 20, 9, 89, 65], ⟨36, true, (136501/1000000)⟩⟩, ⟨.polynomial 68, [83, 76, 80, 25, 60], ⟨148, true, (188101/1000000)⟩⟩, ⟨.polynomial 46, [10, 74, 8, 75, 59], ⟨17, true, (69759/500000)⟩⟩]
def state55 : List Endpoint := [⟨17, true, (69759/500000)⟩, ⟨148, true, (188101/1000000)⟩, ⟨36, true, (136501/1000000)⟩, ⟨169, true, (282613/1000000)⟩, ⟨156, true, (82351/250000)⟩, ⟨129, true, (22887/62500)⟩, ⟨125, true, (243789/500000)⟩, ⟨249, true, (591887/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 6, [32, 75, 6, 76, 60], ⟨127, true, (180203/1000000)⟩⟩, ⟨.polynomial 8, [86, 4, 80, 27, 62], ⟨146, true, (29643/125000)⟩⟩, ⟨.polynomial 65, [0, 77, 78, 6, 62], ⟨167, true, (96621/1000000)⟩⟩, ⟨.polynomial 11, [10, 76, 90, 80, 57], ⟨259, true, (20097/100000)⟩⟩, ⟨.polynomial 66, [48, 100, 92, 97, 37, 96, 72], ⟨236, true, (15671/100000)⟩⟩, ⟨.polynomial 13, [8, 101, 93, 16, 10, 97, 73], ⟨126, true, (165139/1000000)⟩⟩, ⟨.polynomial 15, [85, 16, 9, 99, 34, 98, 75], ⟨369, true, (265727/1000000)⟩⟩, ⟨.polynomial 17, [103, 86, 99, 41, 101, 92, 77], ⟨246, true, (166861/1000000)⟩⟩]
def state56 : List Endpoint := [⟨246, true, (166861/1000000)⟩, ⟨369, true, (265727/1000000)⟩, ⟨126, true, (165139/1000000)⟩, ⟨236, true, (15671/100000)⟩, ⟨259, true, (20097/100000)⟩, ⟨167, true, (96621/1000000)⟩, ⟨146, true, (29643/125000)⟩, ⟨127, true, (180203/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨246, true, (166861/1000000)⟩, ⟨369, true, (265727/1000000)⟩, ⟨126, true, (165139/1000000)⟩, ⟨236, true, (15671/100000)⟩, ⟨259, true, (20097/100000)⟩, ⟨167, true, (96621/1000000)⟩, ⟨146, true, (29643/125000)⟩, ⟨127, true, (180203/1000000)⟩, ⟨17, true, (69759/500000)⟩, ⟨148, true, (188101/1000000)⟩, ⟨36, true, (136501/1000000)⟩, ⟨249, true, (591887/1000000)⟩, ⟨247, true, (116783/250000)⟩, ⟨367, true, (141441/1000000)⟩, ⟨569, true, (63801/500000)⟩, ⟨16, true, (162459/1000000)⟩, ⟨469, true, (6641/20000)⟩, ⟨467, true, (41459/200000)⟩, ⟨156, false, (983/2000)⟩, ⟨69, true, (172523/1000000)⟩, ⟨145, true, (78927/200000)⟩, ⟨124, true, (569053/1000000)⟩, ⟨479, false, (158467/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨137, true, (88237/500000)⟩, ⟨169, false, (16750607931/44000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨345, false, (209959/500000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨19, false, (21915792873/55000000000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (290041/500000)⟩, ⟨349, true, (2676143724201/11000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 21, 25, 26, 27, 28, 29, 31, 35, 40, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 22, [40, 21, 53, 20, 4, 43, 27], ⟨257, true, (53613/250000)⟩⟩, ⟨.polynomial 61, [39, 21, 41, 7, 15, 44, 28], ⟨567, true, (139827/1000000)⟩⟩, ⟨.polynomial 50, [14, 43, 55, 22, 13, 44, 33], ⟨479, true, (178299/1000000)⟩⟩, ⟨.polynomial 51, [16, 44, 41, 50, 4, 45, 21], ⟨379, true, (46701/250000)⟩⟩, ⟨.polynomial 52, [24, 42, 46, 20, 47, 18, 30], ⟨457, true, (208693/1000000)⟩⟩, ⟨.polynomial 53, [15, 24, 6], ⟨39, true, (574751/1000000)⟩⟩, ⟨.polynomial 27, [64, 21, 12], ⟨14, true, (492603/1000000)⟩⟩, ⟨.polynomial 29, [64, 15, 49], ⟨15, true, (162759/500000)⟩⟩]
def state57 : List Endpoint := [⟨15, true, (162759/500000)⟩, ⟨14, true, (492603/1000000)⟩, ⟨39, true, (574751/1000000)⟩, ⟨457, true, (208693/1000000)⟩, ⟨379, true, (46701/250000)⟩, ⟨479, true, (178299/1000000)⟩, ⟨567, true, (139827/1000000)⟩, ⟨257, true, (53613/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 67, [11, 10, 54], ⟨123, true, (414849/1000000)⟩⟩, ⟨.polynomial 30, [12, 63, 10], ⟨239, true, (515437/1000000)⟩⟩, ⟨.polynomial 55, [10, 12, 16], ⟨124, true, (71143/125000)⟩⟩, ⟨.polynomial 31, [11, 66, 28], ⟨247, true, (116789/250000)⟩⟩, ⟨.polynomial 32, [12, 66, 28], ⟨249, true, (591911/1000000)⟩⟩, ⟨.polynomial 33, [12, 20, 55], ⟨125, true, (97531/200000)⟩⟩, ⟨.polynomial 34, [39, 10, 53], ⟨139, true, (228139/500000)⟩⟩, ⟨.polynomial 35, [10, 58, 57], ⟨145, true, (394693/1000000)⟩⟩]
def state58 : List Endpoint := [⟨145, true, (394693/1000000)⟩, ⟨139, true, (228139/500000)⟩, ⟨125, true, (97531/200000)⟩, ⟨249, true, (591911/1000000)⟩, ⟨247, true, (116789/250000)⟩, ⟨124, true, (71143/125000)⟩, ⟨239, true, (515437/1000000)⟩, ⟨123, true, (414849/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 36, [59, 13, 55], ⟨149, true, (364299/1000000)⟩⟩, ⟨.polynomial 62, [59, 15, 22], ⟨156, true, (41181/125000)⟩⟩, ⟨.polynomial 56, [23, 57, 56], ⟨169, true, (282621/1000000)⟩⟩, ⟨.polynomial 37, [0, 53], ⟨69, true, (172537/1000000)⟩⟩, ⟨.polynomial 69, [4], ⟨134, false, (605307/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,3, false⟩, [56, 37, 1, 79, 80, 15], ⟨36, true, (136511/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [54, 68, 24, 25, 10, 72, 65], ⟨467, true, (103659/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 69, 25, 26, 10, 71, 6], ⟨469, true, (66417/200000)⟩⟩]
def state59 : List Endpoint := [⟨469, true, (66417/200000)⟩, ⟨467, true, (103659/500000)⟩, ⟨36, true, (136511/1000000)⟩, ⟨134, false, (605307/1000000)⟩, ⟨69, true, (172537/1000000)⟩, ⟨169, true, (282621/1000000)⟩, ⟨156, true, (41181/125000)⟩, ⟨149, true, (364299/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [48, 1, 79, 24, 85, 17, 32], ⟨16, true, (2031/12500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [49, 2, 80, 25, 29, 69, 65], ⟨569, true, (63809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [54, 68, 69, 21, 19, 18], ⟨17, true, (69763/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [55, 69, 70, 22, 16, 13], ⟨127, true, (180231/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [56, 70, 71, 23, 34, 10], ⟨167, true, (96629/1000000)⟩⟩, ⟨.polynomial 58, [7, 9, 30], ⟨39, true, (22991/40000)⟩⟩, ⟨.polynomial 38, [88, 5, 36], ⟨14, true, (30789/62500)⟩⟩, ⟨.polynomial 1, [89, 11, 7], ⟨49, true, (298811/500000)⟩⟩]
def state60 : List Endpoint := [⟨49, true, (298811/500000)⟩, ⟨14, true, (30789/62500)⟩, ⟨39, true, (22991/40000)⟩, ⟨167, true, (96629/1000000)⟩, ⟨127, true, (180231/1000000)⟩, ⟨17, true, (69763/500000)⟩, ⟨569, true, (63809/500000)⟩, ⟨16, true, (2031/12500)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨49, true, (298811/500000)⟩, ⟨14, true, (30789/62500)⟩, ⟨39, true, (22991/40000)⟩, ⟨167, true, (96629/1000000)⟩, ⟨127, true, (180231/1000000)⟩, ⟨17, true, (69763/500000)⟩, ⟨569, true, (63809/500000)⟩, ⟨16, true, (2031/12500)⟩, ⟨469, true, (66417/200000)⟩, ⟨467, true, (103659/500000)⟩, ⟨134, false, (605307/1000000)⟩, ⟨69, true, (172537/1000000)⟩, ⟨149, true, (364299/1000000)⟩, ⟨145, true, (394693/1000000)⟩, ⟨139, true, (228139/500000)⟩, ⟨124, true, (71143/125000)⟩, ⟨239, true, (515437/1000000)⟩, ⟨123, true, (414849/1000000)⟩, ⟨567, true, (139827/1000000)⟩, ⟨257, true, (53613/250000)⟩, ⟨246, true, (166861/1000000)⟩, ⟨369, true, (265727/1000000)⟩, ⟨148, true, (188101/1000000)⟩, ⟨479, false, (158467/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨169, false, (16750607931/44000000000)⟩, ⟨149, false, (27778759881/55000000000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨139, false, (11768558981/17187500000)⟩, ⟨345, false, (209959/500000)⟩, ⟨125, false, (18955389917/25000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨49, false, (193988161921/250000000000)⟩, ⟨14, false, (692289/1000000)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨134, true, (454689136207/1000000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (76033851263/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2669047139/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 21, 22, 23, 30, 31, 32, 33, 41, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 39, [54, 5, 41], ⟨15, true, (162763/500000)⟩⟩, ⟨.polynomial 42, [21, 53, 10], ⟨247, true, (467179/1000000)⟩⟩, ⟨.polynomial 43, [22, 53, 10], ⟨249, true, (295973/500000)⟩⟩, ⟨.polynomial 44, [22, 7, 44], ⟨125, true, (487683/1000000)⟩⟩, ⟨.polynomial 45, [8, 54, 42], ⟨129, true, (366231/1000000)⟩⟩, ⟨.polynomial 64, [46, 23, 8], ⟨156, true, (20591/62500)⟩⟩, ⟨.polynomial 59, [9, 44, 43], ⟨169, true, (282629/1000000)⟩⟩, ⟨.polynomial 60, [63, 18, 9, 62, 41], ⟨36, true, (68257/500000)⟩⟩]
def state61 : List Endpoint := [⟨36, true, (68257/500000)⟩, ⟨169, true, (282629/1000000)⟩, ⟨156, true, (20591/62500)⟩, ⟨129, true, (366231/1000000)⟩, ⟨125, true, (487683/1000000)⟩, ⟨249, true, (295973/500000)⟩, ⟨247, true, (467179/1000000)⟩, ⟨15, true, (162763/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 70, [64, 30, 9, 54, 18], ⟨48, true, (85099/500000)⟩⟩, ⟨.polynomial 68, [57, 53, 55, 22, 39], ⟨148, true, (94057/500000)⟩⟩, ⟨.polynomial 46, [11, 51, 9, 52, 38], ⟨17, true, (139531/1000000)⟩⟩, ⟨.polynomial 6, [26, 52, 7, 53, 39], ⟨127, true, (45059/250000)⟩⟩, ⟨.polynomial 8, [60, 5, 57, 24, 41], ⟨146, true, (237161/1000000)⟩⟩, ⟨.polynomial 65, [0, 54, 55, 7, 41], ⟨167, true, (96633/1000000)⟩⟩, ⟨.polynomial 11, [11, 53, 64, 57, 37], ⟨259, true, (50247/250000)⟩⟩, ⟨.polynomial 66, [36, 74, 66, 71, 31, 70, 49], ⟨236, true, (6269/40000)⟩⟩]
def state62 : List Endpoint := [⟨236, true, (6269/40000)⟩, ⟨259, true, (50247/250000)⟩, ⟨167, true, (96633/1000000)⟩, ⟨146, true, (237161/1000000)⟩, ⟨127, true, (45059/250000)⟩, ⟨17, true, (139531/1000000)⟩, ⟨148, true, (94057/500000)⟩, ⟨48, true, (85099/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 13, [9, 75, 67, 17, 11, 71, 50], ⟨126, true, (82577/500000)⟩⟩, ⟨.polynomial 15, [62, 17, 10, 73, 31, 72, 52], ⟨369, true, (265741/1000000)⟩⟩, ⟨.polynomial 17, [77, 63, 73, 35, 75, 66, 54], ⟨246, true, (166871/1000000)⟩⟩, ⟨.polynomial 22, [58, 34, 69, 32, 4, 61, 46], ⟨257, true, (214483/1000000)⟩⟩, ⟨.polynomial 50, [18, 60, 70, 33, 17, 61, 51], ⟨479, true, (2229/12500)⟩⟩, ⟨.polynomial 52, [34, 58, 62, 29, 63, 27, 47], ⟨457, true, (2609/12500)⟩⟩, ⟨.polynomial 71, [14, 29, 67], ⟨13, true, (195997/500000)⟩⟩, ⟨.polynomial 27, [78, 30, 10], ⟨14, true, (492641/1000000)⟩⟩]
def state63 : List Endpoint := [⟨14, true, (492641/1000000)⟩, ⟨13, true, (195997/500000)⟩, ⟨457, true, (2609/12500)⟩, ⟨479, true, (2229/12500)⟩, ⟨257, true, (214483/1000000)⟩, ⟨246, true, (166871/1000000)⟩, ⟨369, true, (265741/1000000)⟩, ⟨126, true, (82577/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨14, true, (492641/1000000)⟩, ⟨13, true, (195997/500000)⟩, ⟨457, true, (2609/12500)⟩, ⟨479, true, (2229/12500)⟩, ⟨257, true, (214483/1000000)⟩, ⟨246, true, (166871/1000000)⟩, ⟨369, true, (265741/1000000)⟩, ⟨126, true, (82577/500000)⟩, ⟨236, true, (6269/40000)⟩, ⟨167, true, (96633/1000000)⟩, ⟨146, true, (237161/1000000)⟩, ⟨127, true, (45059/250000)⟩, ⟨17, true, (139531/1000000)⟩, ⟨148, true, (94057/500000)⟩, ⟨48, true, (85099/500000)⟩, ⟨36, true, (68257/500000)⟩, ⟨49, true, (298811/500000)⟩, ⟨16, true, (2031/12500)⟩, ⟨467, true, (103659/500000)⟩, ⟨357, false, (262071/500000)⟩, ⟨247, false, (64659/100000)⟩, ⟨145, false, (545310863793/1000000000000)⟩, ⟨123, false, (11573440641/20000000000)⟩, ⟨235, false, (140637/200000)⟩, ⟨13, false, (579806575569/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (35359825967/125000000000)⟩, ⟨345, true, (162479/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 24, 31, 33, 48, 49, 52, 56, 57, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 82, 84] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 29, [39, 12, 29], ⟨15, true, (325531/1000000)⟩⟩, ⟨.polynomial 67, [9, 8, 32], ⟨123, true, (414879/1000000)⟩⟩, ⟨.polynomial 30, [10, 38, 8], ⟨239, true, (257733/500000)⟩⟩, ⟨.polynomial 55, [8, 10, 13], ⟨124, true, (284593/500000)⟩⟩, ⟨.polynomial 31, [9, 41, 22], ⟨247, true, (467189/1000000)⟩⟩, ⟨.polynomial 33, [9, 16, 34], ⟨125, true, (487719/1000000)⟩⟩, ⟨.polynomial 72, [17, 41, 32], ⟨129, true, (91559/250000)⟩⟩, ⟨.polynomial 35, [9, 37, 36], ⟨145, true, (2467/6250)⟩⟩]
def state64 : List Endpoint := [⟨145, true, (2467/6250)⟩, ⟨129, true, (91559/250000)⟩, ⟨125, true, (487719/1000000)⟩, ⟨247, true, (467189/1000000)⟩, ⟨124, true, (284593/500000)⟩, ⟨239, true, (257733/500000)⟩, ⟨123, true, (414879/1000000)⟩, ⟨15, true, (325531/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 36, [38, 11, 34], ⟨149, true, (2277/6250)⟩⟩, ⟨.polynomial 56, [18, 35, 34], ⟨169, true, (282633/1000000)⟩⟩, ⟨.polynomial 69, [2], ⟨134, false, (3783/6250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [35, 42, 28, 26, 25, 43, 24], ⟨468, true, (3993/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [34, 43, 19, 20, 7, 45, 42], ⟨467, true, (6479/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, true⟩, [33, 0, 50, 18, 36, 47, 32], ⟨356, false, (532469/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [35, 43, 44, 16, 14, 13], ⟨17, true, (27907/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [36, 44, 45, 17, 11, 9], ⟨127, true, (180249/1000000)⟩⟩]
def state65 : List Endpoint := [⟨127, true, (180249/1000000)⟩, ⟨17, true, (27907/200000)⟩, ⟨356, false, (532469/1000000)⟩, ⟨467, true, (6479/31250)⟩, ⟨468, true, (3993/31250)⟩, ⟨134, false, (3783/6250)⟩, ⟨169, true, (282633/1000000)⟩, ⟨149, true, (2277/6250)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-195997/500000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-298811/500000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-492641/1000000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-257733/500000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-91559/250000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((3783/6250),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-2277/6250),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-3993/31250),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-282633/1000000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-27907/200000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (5,9,1,6) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[6]), (1,[4, 13]), (1,[5, 12]), (-1,[12]), ((-449/1000),[])]
namespace CoordinateRelation33
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (32569849/25000000)
end CoordinateRelation33
def factor33 : Polynomial := [((532469/1000000),[4, 13]), ((4814531/6250000),[2, 13]), ((-532469/1000000),[12]), ((-4814531/6250000),[2]), ((-32569849/25000000),[6, 13]), ((32569849/25000000),[6]), ((32569849/25000000),[7, 12]), ((-32569849/25000000),[4, 7])]
def factor34 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-414879/1000000),[])]
def factor35 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-180249/1000000),[])]
namespace CoordinateRelation36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation36
def factor36 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (195997/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((195997/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (298811/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((298811/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (492641/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((492641/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (257733/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((257733/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (91559/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((91559/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (3783/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((3783/6250):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (2277/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((2277/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (3993/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((3993/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (282633/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((282633/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (27907/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((27907/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (5,9,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (1329/2500) (3049/10000) (32569849/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (1329/2500) (282633/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (282633/1000000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (532469/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((532469/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨123, true, (414879/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((414879/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (180249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((180249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation36.terms (by simpa [CoordinateRelation36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((147967/1000000),(199381/1000000)), ((77233/500000),(98313/500000)), ((707609/1000000),(778597/1000000)), ((466361/1000000),(568341/1000000)), ((89739/125000),(390799/500000)), ((684909/1000000),(740831/1000000)), ((16177/50000),(358359/1000000)), ((322819/1000000),(175371/500000)), ((116163/500000),(344667/1000000)), ((345747/500000),(762871/1000000)), ((189507/200000),1), ((74147/500000),(125137/500000)), ((7093/15625),(243223/500000)), ((487163/500000),1)]

def box0 : Box := [((26451/200000),(330289/1000000)), ((2693/20000),(77929/200000)), ((290041/500000),(837521/1000000)), ((429727/1000000),(35151/50000)), ((290041/500000),(837521/1000000)), ((9764/15625),(82293/100000)), ((34313/125000),(88983/200000)), ((37299/125000),(14571/31250)), ((83311/500000),(205241/500000)), ((611577/1000000),(823041/1000000)), ((382623/500000),1), ((66157/500000),(49609/100000)), ((156153/500000),(31657/55000)), ((822779/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(26451/200000)⟩, ⟨1,1,true,(2693/20000)⟩, ⟨2,0,false,(35489/100000)⟩, ⟨2,5,true,(120059/200000)⟩, ⟨3,13,true,(822779/1000000)⟩, ⟨4,0,false,(330289/1000000)⟩, ⟨4,5,true,(9764/15625)⟩, ⟨5,11,true,(66157/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((26451/200000),(330289/1000000)), ((2693/20000),(64411/200000)), ((162529/250000),(209261/250000)), ((429727/1000000),(300731/500000)), ((290041/500000),(837521/1000000)), ((9764/15625),(82293/100000)), ((34313/125000),(88983/200000)), ((37299/125000),(14571/31250)), ((83311/500000),(205241/500000)), ((611577/1000000),(823041/1000000)), ((848253/1000000),1), ((66157/500000),(218609/500000)), ((187871/500000),(31657/55000)), ((10961/12500),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(64411/200000)⟩, ⟨6,2,true,(162529/250000)⟩, ⟨7,12,true,(187871/500000)⟩, ⟨8,2,false,(209261/250000)⟩, ⟨8,10,true,(848253/1000000)⟩, ⟨8,11,false,(218609/500000)⟩, ⟨9,3,false,(300731/500000)⟩, ⟨10,13,true,(10961/12500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((26451/200000),(330289/1000000)), ((2693/20000),(64411/200000)), ((162529/250000),(209261/250000)), ((429727/1000000),(300731/500000)), ((623673/1000000),(837521/1000000)), ((9764/15625),(159721/200000)), ((34313/125000),(407837/1000000)), ((37299/125000),(212801/500000)), ((83311/500000),(205241/500000)), ((611577/1000000),(159721/200000)), ((848253/1000000),1), ((66157/500000),(21267/50000)), ((187871/500000),(31657/55000)), ((904223/1000000),1)]
def cutGroup2 : List Cut := [⟨11,4,true,(623673/1000000)⟩, ⟨11,5,false,(159721/200000)⟩, ⟨11,13,true,(904223/1000000)⟩, ⟨12,11,false,(21267/50000)⟩, ⟨13,7,false,(231621/500000)⟩, ⟨14,6,false,(407837/1000000)⟩, ⟨14,7,false,(212801/500000)⟩, ⟨15,9,false,(159721/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((26451/200000),(73647/250000)), ((2693/20000),(64411/200000)), ((162529/250000),(209261/250000)), ((429727/1000000),(300731/500000)), ((623673/1000000),(837521/1000000)), ((9764/15625),(159721/200000)), ((140649/500000),(407837/1000000)), ((308933/1000000),(212801/500000)), ((209401/1000000),(39193/100000)), ((641403/1000000),(78627/100000)), ((848253/1000000),1), ((66157/500000),(21267/50000)), ((187871/500000),(31657/55000)), ((904223/1000000),1)]
def cutGroup3 : List Cut := [⟨16,9,false,(787171/1000000)⟩, ⟨17,8,true,(209401/1000000)⟩, ⟨18,9,false,(78627/100000)⟩, ⟨19,6,true,(140649/500000)⟩, ⟨20,8,false,(39193/100000)⟩, ⟨21,9,true,(641403/1000000)⟩, ⟨22,0,false,(73647/250000)⟩, ⟨22,7,true,(308933/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((33101/250000),(73647/250000)), ((2693/20000),(287611/1000000)), ((162529/250000),(801731/1000000)), ((429727/1000000),(300731/500000)), ((623673/1000000),(801731/1000000)), ((9764/15625),(159721/200000)), ((302131/1000000),(407837/1000000)), ((308933/1000000),(212801/500000)), ((209401/1000000),(39193/100000)), ((641403/1000000),(78627/100000)), ((848253/1000000),1), ((33101/250000),(16783/50000)), ((187871/500000),(31657/55000)), ((904223/1000000),1)]
def cutGroup4 : List Cut := [⟨23,1,false,(287611/1000000)⟩, ⟨23,6,true,(302131/1000000)⟩, ⟨24,4,false,(209261/250000)⟩, ⟨25,0,true,(33101/250000)⟩, ⟨26,11,true,(33101/250000)⟩, ⟨27,2,false,(801731/1000000)⟩, ⟨27,11,false,(16783/50000)⟩, ⟨28,4,false,(801731/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((14123/100000),(73647/250000)), ((145209/1000000),(287611/1000000)), ((162529/250000),(801731/1000000)), ((434191/1000000),(300731/500000)), ((632299/1000000),(801731/1000000)), ((9764/15625),(156337/200000)), ((302131/1000000),(407837/1000000)), ((308933/1000000),(204357/500000)), ((209401/1000000),(39193/100000)), ((641403/1000000),(78627/100000)), ((848253/1000000),1), ((33101/250000),(16783/50000)), ((187871/500000),(2769/5000)), ((904223/1000000),1)]
def cutGroup5 : List Cut := [⟨29,5,false,(156337/200000)⟩, ⟨29,12,false,(2769/5000)⟩, ⟨30,1,true,(28647/200000)⟩, ⟨31,3,true,(434191/1000000)⟩, ⟨32,4,true,(632299/1000000)⟩, ⟨33,7,false,(204357/500000)⟩, ⟨0,0,true,(14123/100000)⟩, ⟨1,1,true,(145209/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((14123/100000),(72261/250000)), ((145209/1000000),(135491/500000)), ((26427/40000),(801731/1000000)), ((434191/1000000),(300731/500000)), ((632299/1000000),(801731/1000000)), ((633871/1000000),(156337/200000)), ((302131/1000000),(407837/1000000)), ((308933/1000000),(204357/500000)), ((209401/1000000),(39193/100000)), ((641403/1000000),(78627/100000)), ((848253/1000000),1), ((28331/200000),(16783/50000)), ((187871/500000),(2769/5000)), ((904223/1000000),1)]
def cutGroup6 : List Cut := [⟨2,0,false,(292751/1000000)⟩, ⟨2,5,true,(157541/250000)⟩, ⟨4,0,false,(72261/250000)⟩, ⟨4,5,true,(633871/1000000)⟩, ⟨5,11,true,(28331/200000)⟩, ⟨6,1,false,(57253/200000)⟩, ⟨6,2,true,(26427/40000)⟩, ⟨34,1,false,(135491/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((14123/100000),(72261/250000)), ((145209/1000000),(135491/500000)), ((337979/500000),(398871/500000)), ((434191/1000000),(37377/62500)), ((646847/1000000),(801731/1000000)), ((633871/1000000),(772557/1000000)), ((302131/1000000),(407837/1000000)), ((308933/1000000),(204357/500000)), ((209401/1000000),(39193/100000)), ((641403/1000000),(78627/100000)), ((453449/500000),1), ((28331/200000),(314463/1000000)), ((392839/1000000),(2769/5000)), ((904223/1000000),1)]
def cutGroup7 : List Cut := [⟨34,2,true,(337979/500000)⟩, ⟨7,12,true,(392839/1000000)⟩, ⟨8,2,false,(398871/500000)⟩, ⟨8,10,true,(453449/500000)⟩, ⟨8,11,false,(314463/1000000)⟩, ⟨9,3,false,(37377/62500)⟩, ⟨11,4,true,(646847/1000000)⟩, ⟨11,5,false,(772557/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((14123/100000),(72261/250000)), ((145209/1000000),(135491/500000)), ((704047/1000000),(398871/500000)), ((434191/1000000),(37377/62500)), ((133777/200000),(801731/1000000)), ((684909/1000000),(772557/1000000)), ((302131/1000000),(358359/1000000)), ((308933/1000000),(181693/500000)), ((209401/1000000),(39193/100000)), ((641403/1000000),(78627/100000)), ((453449/500000),1), ((28331/200000),(314463/1000000)), ((409541/1000000),(547723/1000000)), ((929269/1000000),1)]
def cutGroup8 : List Cut := [⟨11,12,false,(547723/1000000)⟩, ⟨11,13,true,(929269/1000000)⟩, ⟨13,12,true,(409541/1000000)⟩, ⟨14,2,true,(704047/1000000)⟩, ⟨14,5,true,(684909/1000000)⟩, ⟨14,6,false,(358359/1000000)⟩, ⟨14,7,false,(181693/500000)⟩, ⟨15,4,true,(133777/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((14123/100000),(72261/250000)), ((145209/1000000),(60051/250000)), ((704047/1000000),(398871/500000)), ((434191/1000000),(37377/62500)), ((133777/200000),(801731/1000000)), ((684909/1000000),(772557/1000000)), ((60479/200000),(358359/1000000)), ((308933/1000000),(181693/500000)), ((116163/500000),(344667/1000000)), ((641403/1000000),(762871/1000000)), ((453449/500000),1), ((28331/200000),(314463/1000000)), ((409541/1000000),(542387/1000000)), ((929269/1000000),1)]
def cutGroup9 : List Cut := [⟨15,9,false,(762871/1000000)⟩, ⟨15,12,false,(542387/1000000)⟩, ⟨17,8,true,(110509/500000)⟩, ⟨35,8,true,(116163/500000)⟩, ⟨19,1,false,(60051/250000)⟩, ⟨19,6,true,(60479/200000)⟩, ⟨19,8,false,(9263/25000)⟩, ⟨20,8,false,(344667/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((14123/100000),(199381/1000000)), ((145209/1000000),(98313/500000)), ((704047/1000000),(398871/500000)), ((434191/1000000),(568341/1000000)), ((133777/200000),(398871/500000)), ((684909/1000000),(772557/1000000)), ((16177/50000),(358359/1000000)), ((322819/1000000),(181693/500000)), ((116163/500000),(344667/1000000)), ((345747/500000),(762871/1000000)), ((453449/500000),1), ((28331/200000),(314463/1000000)), ((409541/1000000),(517399/1000000)), ((929269/1000000),1)]
def cutGroup10 : List Cut := [⟨21,9,true,(345747/500000)⟩, ⟨22,0,false,(199381/1000000)⟩, ⟨22,3,false,(568341/1000000)⟩, ⟨22,7,true,(322819/1000000)⟩, ⟨23,1,false,(98313/500000)⟩, ⟨23,6,true,(16177/50000)⟩, ⟨23,12,false,(517399/1000000)⟩, ⟨24,4,false,(398871/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((142521/1000000),(199381/1000000)), ((145209/1000000),(98313/500000)), ((704047/1000000),(390799/500000)), ((11419/25000),(568341/1000000)), ((704693/1000000),(390799/500000)), ((684909/1000000),(750039/1000000)), ((16177/50000),(358359/1000000)), ((322819/1000000),(181693/500000)), ((116163/500000),(344667/1000000)), ((345747/500000),(762871/1000000)), ((453449/500000),1), ((142521/1000000),(127051/500000)), ((409541/1000000),(517399/1000000)), ((929269/1000000),1)]
def cutGroup11 : List Cut := [⟨25,0,true,(142521/1000000)⟩, ⟨26,11,true,(142521/1000000)⟩, ⟨27,2,false,(390799/500000)⟩, ⟨27,3,true,(11419/25000)⟩, ⟨27,11,false,(127051/500000)⟩, ⟨28,4,false,(390799/500000)⟩, ⟨29,4,true,(704693/1000000)⟩, ⟨29,5,false,(750039/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((147967/1000000),(199381/1000000)), ((77233/500000),(98313/500000)), ((707609/1000000),(390799/500000)), ((11419/25000),(568341/1000000)), ((704693/1000000),(390799/500000)), ((684909/1000000),(750039/1000000)), ((16177/50000),(358359/1000000)), ((322819/1000000),(181693/500000)), ((116163/500000),(344667/1000000)), ((345747/500000),(762871/1000000)), ((453449/500000),1), ((74147/500000),(127051/500000)), ((10569/25000),(243223/500000)), ((929269/1000000),1)]
def cutGroup12 : List Cut := [⟨29,12,false,(243223/500000)⟩, ⟨30,1,true,(153081/1000000)⟩, ⟨36,2,true,(704693/1000000)⟩, ⟨0,0,true,(147967/1000000)⟩, ⟨1,1,true,(77233/500000)⟩, ⟨5,11,true,(74147/500000)⟩, ⟨34,2,true,(707609/1000000)⟩, ⟨7,12,true,(10569/25000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((147967/1000000),(199381/1000000)), ((77233/500000),(98313/500000)), ((707609/1000000),(778597/1000000)), ((466361/1000000),(568341/1000000)), ((89739/125000),(390799/500000)), ((684909/1000000),(740831/1000000)), ((16177/50000),(358359/1000000)), ((322819/1000000),(181693/500000)), ((116163/500000),(344667/1000000)), ((345747/500000),(762871/1000000)), ((189507/200000),1), ((74147/500000),(125137/500000)), ((10569/25000),(243223/500000)), ((487163/500000),1)]
def cutGroup13 : List Cut := [⟨8,2,false,(778597/1000000)⟩, ⟨8,3,true,(466361/1000000)⟩, ⟨8,10,true,(189507/200000)⟩, ⟨8,11,false,(125137/500000)⟩, ⟨10,13,true,(942917/1000000)⟩, ⟨11,4,true,(89739/125000)⟩, ⟨11,5,false,(740831/1000000)⟩, ⟨11,13,true,(487163/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨13,7,false,(175371/500000)⟩, ⟨13,12,true,(7093/15625)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor14.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor14 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  exact coordinate_false p hbox hs hstate65

end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hAFP hAFQ hACP hAEP
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmppp
