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

/-! The scalar contradiction of the BC/SH route rpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppp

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

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,4,2) false, Bracket.fact (7,4,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,5) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (7,4,2) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,5,8) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,2) false) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht16 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb21 := (Bracket.fact (2,9,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(1,[45, 16]), (-1,[14, 56]), (-1,[46, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(-1,[24, 146]), (1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 4 2 3 6 7
def clause : Clause := [[(1,[236, 47]), (-1,[367, 24]), (-1,[267, 34]), (-1,[237, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(1,[126, 47]), (-1,[167, 24]), (-1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 7 0 4 1 6
def clause : Clause := [[(-1,[14, 267]), (-1,[146, 27]), (1,[16, 247]), (-1,[46, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(-1,[367, 149]), (-1,[679, 134]), (1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 0 2 4 1
def clause : Clause := [[(-1,[24, 167]), (1,[124, 67]), (-1,[14, 267]), (-1,[12, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (9,6,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (0,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (1,9,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := earSupportTerms (0,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨4,0,5,1,9⟩
def clause : Clause := [[(-1,[45, 149]), (-1,[14, 459]), (1,[49, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(-1,[46, 169]), (1,[16, 469]), (-1,[69, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (-1,[346, 12]), (-1,[46, 123]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (1,[124, 36]), (-1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,1,6,9)
def clause : Clause := [[(-1,[16]), (1,[69]), (1,[19]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (4,5,9,7,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,2,0,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,4,8,6) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    signed_clause hs C47.terms (by
      have h := p.upper_area.1
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,7,6) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 59, 54], ⟨146, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [13, 54, 26], ⟨47, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [6, 45, 27], ⟨247, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [63, 59, 62, 60, 16], ⟨16, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [52, 46, 51, 47, 1], ⟨126, true, (105997/1000000)⟩⟩, ⟨.polynomial 5, [73, 31, 64, 53, 17], ⟨246, true, (72623/500000)⟩⟩, ⟨.polynomial 6, [69, 30, 66, 43, 9], ⟨48, true, (100291/1000000)⟩⟩, ⟨.polynomial 7, [67, 35, 0, 36, 20], ⟨148, true, (11149/100000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (11149/100000)⟩, ⟨48, true, (100291/1000000)⟩, ⟨246, true, (72623/500000)⟩, ⟨126, true, (105997/1000000)⟩, ⟨16, true, (131143/1000000)⟩, ⟨247, false, (138099/200000)⟩, ⟨47, false, (566989/1000000)⟩, ⟨146, false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 30, 60, 37, 18], ⟨149, true, (23039/200000)⟩⟩, ⟨.polynomial 9, [69, 30, 5, 34, 8], ⟨17, true, (135343/1000000)⟩⟩, ⟨.polynomial 10, [58, 31, 5, 35, 9], ⟨127, true, (65609/500000)⟩⟩, ⟨.polynomial 11, [42, 79, 53, 74, 61, 70, 9], ⟨236, true, (56661/500000)⟩⟩, ⟨.polynomial 12, [33, 80, 54, 72, 1, 71, 10], ⟨126, true, (161709/1000000)⟩⟩, ⟨.polynomial 13, [47, 71, 33, 76, 45, 72, 25], ⟨369, true, (161999/1000000)⟩⟩, ⟨.polynomial 14, [74, 56, 40, 79, 73, 3, 11], ⟨16, true, (74361/500000)⟩⟩, ⟨.polynomial 15, [76, 49, 71, 53, 74, 50, 29], ⟨456, true, (39731/250000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (39731/250000)⟩, ⟨16, true, (74361/500000)⟩, ⟨369, true, (161999/1000000)⟩, ⟨126, true, (161709/1000000)⟩, ⟨236, true, (56661/500000)⟩, ⟨127, true, (65609/500000)⟩, ⟨17, true, (135343/1000000)⟩, ⟨149, true, (23039/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [10, 49, 58, 54, 62, 50, 22], ⟨467, true, (59793/500000)⟩⟩, ⟨.polynomial 17, [11, 49, 58, 55, 61, 51, 23], ⟨469, true, (4013/25000)⟩⟩, ⟨.polynomial 18, [49, 9, 35, 56, 4, 43, 17], ⟨379, true, (115081/1000000)⟩⟩, ⟨.polynomial 19, [87, 40, 79, 61, 86, 2, 23], ⟨67, true, (103373/1000000)⟩⟩, ⟨.polynomial 20, [88, 40, 80, 61, 87, 2, 24], ⟨69, true, (35453/250000)⟩⟩, ⟨.polynomial 21, [80, 77, 5], ⟨45, true, (86231/250000)⟩⟩, ⟨.polynomial 22, [34, 81, 7], ⟨146, false, (511267/1000000)⟩⟩, ⟨.polynomial 23, [35, 13, 48], ⟨47, false, (262323/500000)⟩⟩]
def state2 : List Endpoint := [⟨47, false, (262323/500000)⟩, ⟨146, false, (511267/1000000)⟩, ⟨45, true, (86231/250000)⟩, ⟨69, true, (35453/250000)⟩, ⟨67, true, (103373/1000000)⟩, ⟨379, true, (115081/1000000)⟩, ⟨469, true, (4013/25000)⟩, ⟨467, true, (59793/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [9, 33, 75], ⟨168, false, (511267/1000000)⟩⟩, ⟨.polynomial 25, [76, 4, 41], ⟨89, true, (81953/250000)⟩⟩, ⟨.polynomial 26, [14, 68, 57], ⟨237, true, (149661/500000)⟩⟩, ⟨.polynomial 27, [31, 16, 52], ⟨247, false, (652277/1000000)⟩⟩, ⟨.polynomial 28, [61, 9, 47], ⟨139, true, (301081/1000000)⟩⟩, ⟨.polynomial 29, [54, 12, 50], ⟨146, true, (152793/500000)⟩⟩, ⟨.polynomial 30, [50, 38], ⟨69, true, (80399/500000)⟩⟩, ⟨.polynomial 31, [91, 39], ⟨49, true, (199989/500000)⟩⟩]
def state3 : List Endpoint := [⟨49, true, (199989/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨146, true, (152793/500000)⟩, ⟨139, true, (301081/1000000)⟩, ⟨247, false, (652277/1000000)⟩, ⟨237, true, (149661/500000)⟩, ⟨89, true, (81953/250000)⟩, ⟨168, false, (511267/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [5, 4], ⟨234, true, (10847/100000)⟩⟩, ⟨.polynomial 33, [53, 10], ⟨149, true, (139563/1000000)⟩⟩, ⟨.polynomial 34, [54, 9], ⟨189, true, (139563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,9, false⟩, [49, 69, 20, 97, 3, 71, 1], ⟨469, true, (91881/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [50, 70, 21, 98, 10, 66, 1], ⟨689, true, (16581/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [49, 7, 22, 96, 49], ⟨16, false, (354403/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,4, false⟩, [50, 8, 23, 97, 106, 86], ⟨246, true, (150919/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [51, 9, 24, 98, 102, 77], ⟨346, true, (154371/1000000)⟩⟩]
def state4 : List Endpoint := [⟨346, true, (154371/1000000)⟩, ⟨246, true, (150919/1000000)⟩, ⟨16, false, (354403/1000000)⟩, ⟨689, true, (16581/125000)⟩, ⟨469, true, (91881/500000)⟩, ⟨189, true, (139563/1000000)⟩, ⟨149, true, (139563/1000000)⟩, ⟨234, true, (10847/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨346, true, (154371/1000000)⟩, ⟨246, true, (150919/1000000)⟩, ⟨16, false, (354403/1000000)⟩, ⟨689, true, (16581/125000)⟩, ⟨469, true, (91881/500000)⟩, ⟨149, true, (139563/1000000)⟩, ⟨234, true, (10847/100000)⟩, ⟨69, true, (80399/500000)⟩, ⟨146, true, (152793/500000)⟩, ⟨139, true, (301081/1000000)⟩, ⟨247, false, (652277/1000000)⟩, ⟨237, true, (149661/500000)⟩, ⟨47, false, (262323/500000)⟩, ⟨45, true, (86231/250000)⟩, ⟨67, true, (103373/1000000)⟩, ⟨467, true, (59793/500000)⟩, ⟨126, true, (161709/1000000)⟩, ⟨17, true, (135343/1000000)⟩, ⟨148, true, (11149/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 16, 18, 20, 23, 27, 30, 32, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 65, 67, 68, 69, 70, 71, 73, 74, 75, 77, 78, 79, 80, 81, 82, 85, 88, 89, 91, 92, 95, 96, 99, 100, 103, 104, 106, 107, 108, 109] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [12, 15, 14, 64, 71, 6, 11], ⟨236, true, (132621/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,8, false⟩, [13, 16, 15, 65, 68, 58, 55], ⟨268, true, (12597/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,1, true⟩, [32, 6, 9, 66, 33, 7], ⟨146, false, (101967/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [13, 18, 59, 4, 72, 68, 20], ⟨16, true, (94243/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [1, 43, 19, 46, 69, 0], ⟨17, true, (6439/40000)⟩⟩, ⟨.polynomial 35, [70, 32], ⟨49, true, (460923/1000000)⟩⟩, ⟨.polynomial 0, [37, 70, 2], ⟨146, false, (471503/1000000)⟩⟩, ⟨.polynomial 1, [38, 2, 49], ⟨47, false, (249507/500000)⟩⟩]
def state5 : List Endpoint := [⟨47, false, (249507/500000)⟩, ⟨146, false, (471503/1000000)⟩, ⟨49, true, (460923/1000000)⟩, ⟨17, true, (6439/40000)⟩, ⟨16, true, (94243/500000)⟩, ⟨146, false, (101967/200000)⟩, ⟨268, true, (12597/100000)⟩, ⟨236, true, (132621/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 36, [36, 4, 68], ⟨168, false, (471503/1000000)⟩⟩, ⟨.polynomial 37, [69, 16, 12], ⟨89, true, (193223/500000)⟩⟩, ⟨.polynomial 38, [9, 26, 59], ⟨123, true, (38733/100000)⟩⟩, ⟨.polynomial 39, [10, 67, 58], ⟨237, true, (318621/1000000)⟩⟩, ⟨.polynomial 40, [13, 68, 27], ⟨247, true, (72701/200000)⟩⟩, ⟨.polynomial 41, [69, 11, 49], ⟨278, true, (31197/100000)⟩⟩, ⟨.polynomial 6, [80, 32, 79, 65, 36], ⟨48, true, (105591/1000000)⟩⟩, ⟨.polynomial 7, [80, 59, 0, 60, 47], ⟨148, true, (112439/1000000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (112439/1000000)⟩, ⟨48, true, (105591/1000000)⟩, ⟨278, true, (31197/100000)⟩, ⟨247, true, (72701/200000)⟩, ⟨237, true, (318621/1000000)⟩, ⟨123, true, (38733/100000)⟩, ⟨89, true, (193223/500000)⟩, ⟨168, false, (471503/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 42, [29, 21, 81, 59, 46], ⟨145, true, (537/4000)⟩⟩, ⟨.polynomial 9, [82, 56, 13, 59, 10], ⟨17, true, (87031/500000)⟩⟩, ⟨.polynomial 10, [76, 57, 34, 60, 11], ⟨127, true, (168781/1000000)⟩⟩, ⟨.polynomial 43, [83, 57, 26, 27, 21], ⟨469, true, (105931/500000)⟩⟩, ⟨.polynomial 11, [67, 90, 76, 86, 8, 84, 12], ⟨236, true, (136143/1000000)⟩⟩, ⟨.polynomial 12, [60, 91, 77, 86, 2, 85, 13], ⟨126, true, (95369/500000)⟩⟩, ⟨.polynomial 13, [71, 16, 60, 88, 31, 86, 53], ⟨369, true, (46799/250000)⟩⟩, ⟨.polynomial 44, [89, 1, 23, 92, 87, 12, 46], ⟨36, true, (22429/200000)⟩⟩]
def state7 : List Endpoint := [⟨36, true, (22429/200000)⟩, ⟨369, true, (46799/250000)⟩, ⟨126, true, (95369/500000)⟩, ⟨236, true, (136143/1000000)⟩, ⟨469, true, (105931/500000)⟩, ⟨127, true, (168781/1000000)⟩, ⟨17, true, (87031/500000)⟩, ⟨145, true, (537/4000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 15, [37, 73, 87, 76, 88, 74, 57], ⟨456, true, (84107/500000)⟩⟩, ⟨.polynomial 16, [26, 73, 81, 77, 12, 74, 50], ⟨467, true, (132293/1000000)⟩⟩, ⟨.polynomial 18, [73, 31, 61, 78, 3, 68, 19], ⟨379, true, (148163/1000000)⟩⟩, ⟨.polynomial 19, [97, 66, 92, 83, 96, 1, 50], ⟨67, true, (104721/1000000)⟩⟩, ⟨.polynomial 21, [92, 91, 3], ⟨45, true, (177107/500000)⟩⟩, ⟨.polynomial 23, [60, 11, 71], ⟨47, false, (485927/1000000)⟩⟩, ⟨.polynomial 45, [94, 2, 4], ⟨47, true, (165007/500000)⟩⟩, ⟨.polynomial 46, [95, 38, 11], ⟨49, true, (23283/50000)⟩⟩]
def state8 : List Endpoint := [⟨49, true, (23283/50000)⟩, ⟨47, true, (165007/500000)⟩, ⟨47, false, (485927/1000000)⟩, ⟨45, true, (177107/500000)⟩, ⟨67, true, (104721/1000000)⟩, ⟨379, true, (148163/1000000)⟩, ⟨467, true, (132293/1000000)⟩, ⟨456, true, (84107/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨49, true, (23283/50000)⟩, ⟨47, true, (165007/500000)⟩, ⟨47, false, (485927/1000000)⟩, ⟨45, true, (177107/500000)⟩, ⟨67, true, (104721/1000000)⟩, ⟨379, true, (148163/1000000)⟩, ⟨467, true, (132293/1000000)⟩, ⟨36, true, (22429/200000)⟩, ⟨126, true, (95369/500000)⟩, ⟨236, true, (136143/1000000)⟩, ⟨127, true, (168781/1000000)⟩, ⟨17, true, (87031/500000)⟩, ⟨145, true, (537/4000)⟩, ⟨148, true, (112439/1000000)⟩, ⟨278, true, (31197/100000)⟩, ⟨89, true, (193223/500000)⟩, ⟨168, false, (471503/1000000)⟩, ⟨146, false, (471503/1000000)⟩, ⟨16, true, (94243/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 15, 16, 18, 22, 23, 25, 28, 39, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 26, [9, 54, 46], ⟨237, true, (322143/1000000)⟩⟩, ⟨.polynomial 27, [24, 11, 43], ⟨247, false, (307357/500000)⟩⟩, ⟨.polynomial 28, [49, 7, 39], ⟨139, true, (334163/1000000)⟩⟩, ⟨.polynomial 29, [45, 9, 42], ⟨146, true, (318293/1000000)⟩⟩, ⟨.polynomial 32, [3, 2], ⟨234, true, (128569/1000000)⟩⟩, ⟨.polynomial 33, [43, 22], ⟨149, true, (18801/125000)⟩⟩, ⟨.polynomial 34, [44, 22], ⟨189, true, (18801/125000)⟩⟩, ⟨.polynomial 47, [19], ⟨134, false, (3463/4000)⟩⟩]
def state9 : List Endpoint := [⟨134, false, (3463/4000)⟩, ⟨189, true, (18801/125000)⟩, ⟨149, true, (18801/125000)⟩, ⟨234, true, (128569/1000000)⟩, ⟨146, true, (318293/1000000)⟩, ⟨139, true, (334163/1000000)⟩, ⟨247, false, (307357/500000)⟩, ⟨237, true, (322143/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [41, 56, 26, 15, 23, 53, 1], ⟨689, true, (18013/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [40, 5, 27, 71, 40], ⟨16, false, (5339/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [41, 6, 28, 72, 40, 69], ⟨69, false, (36939/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,4, false⟩, [42, 7, 29, 73, 79, 67], ⟨246, true, (15363/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,9, false⟩, [43, 8, 30, 74, 12, 6], ⟨469, true, (107707/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,8, false⟩, [44, 9, 31, 75, 41, 26], ⟨168, false, (443357/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,5, true⟩, [45, 56, 25, 15, 48, 66, 36], ⟨357, false, (645333/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [17, 21, 19, 77, 84, 10, 14], ⟨236, true, (3613/25000)⟩⟩]
def state10 : List Endpoint := [⟨236, true, (3613/25000)⟩, ⟨357, false, (645333/1000000)⟩, ⟨168, false, (443357/1000000)⟩, ⟨469, true, (107707/500000)⟩, ⟨246, true, (15363/100000)⟩, ⟨69, false, (36939/100000)⟩, ⟨16, false, (5339/15625)⟩, ⟨689, true, (18013/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 2,8, false⟩, [18, 22, 20, 78, 81, 71, 30], ⟨268, true, (134907/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [15, 23, 71, 5, 84, 80, 28], ⟨16, true, (25523/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, true⟩, [16, 24, 72, 6, 44, 70, 3], ⟨356, false, (593479/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [36, 58, 25, 61, 82, 1], ⟨17, true, (177159/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [37, 59, 26, 62, 72, 42, 1], ⟨357, false, (623431/1000000)⟩⟩, ⟨.polynomial 0, [52, 83, 3], ⟨146, false, (91161/200000)⟩⟩, ⟨.polynomial 1, [53, 2, 64], ⟨47, false, (48283/100000)⟩⟩, ⟨.polynomial 48, [85, 42, 10], ⟨49, true, (117303/250000)⟩⟩]
def state11 : List Endpoint := [⟨49, true, (117303/250000)⟩, ⟨47, false, (48283/100000)⟩, ⟨146, false, (91161/200000)⟩, ⟨357, false, (623431/1000000)⟩, ⟨17, true, (177159/1000000)⟩, ⟨356, false, (593479/1000000)⟩, ⟨16, true, (25523/125000)⟩, ⟨268, true, (134907/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 37, [82, 43, 15], ⟨89, true, (198951/500000)⟩⟩, ⟨.polynomial 38, [9, 33, 73], ⟨123, true, (214129/500000)⟩⟩, ⟨.polynomial 39, [10, 80, 72], ⟨237, true, (8263/25000)⟩⟩, ⟨.polynomial 40, [15, 81, 33], ⟨247, true, (378923/1000000)⟩⟩, ⟨.polynomial 41, [82, 11, 64], ⟨278, true, (320907/1000000)⟩⟩, ⟨.polynomial 6, [93, 42, 92, 79, 21], ⟨48, true, (107177/1000000)⟩⟩, ⟨.polynomial 7, [93, 74, 0, 42, 62], ⟨148, true, (14299/125000)⟩⟩, ⟨.polynomial 42, [34, 25, 94, 74, 61], ⟨145, true, (35093/250000)⟩⟩]
def state12 : List Endpoint := [⟨145, true, (35093/250000)⟩, ⟨148, true, (14299/125000)⟩, ⟨48, true, (107177/1000000)⟩, ⟨278, true, (320907/1000000)⟩, ⟨247, true, (378923/1000000)⟩, ⟨237, true, (8263/25000)⟩, ⟨123, true, (214129/500000)⟩, ⟨89, true, (198951/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 9, [95, 71, 14, 74, 10], ⟨17, true, (9163/50000)⟩⟩, ⟨.polynomial 10, [89, 72, 41, 75, 11], ⟨127, true, (180517/1000000)⟩⟩, ⟨.polynomial 43, [96, 72, 53, 30, 24], ⟨469, true, (5643/25000)⟩⟩, ⟨.polynomial 12, [74, 103, 89, 98, 1, 97, 12], ⟨126, true, (199391/1000000)⟩⟩, ⟨.polynomial 13, [84, 12, 74, 100, 33, 98, 67], ⟨369, true, (38461/200000)⟩⟩, ⟨.polynomial 49, [32, 19, 88, 103, 11, 99, 60], ⟨36, true, (120423/1000000)⟩⟩, ⟨.polynomial 15, [41, 86, 99, 89, 100, 87, 71], ⟨456, true, (169523/1000000)⟩⟩, ⟨.polynomial 16, [27, 86, 93, 90, 11, 87, 64], ⟨467, true, (2107/15625)⟩⟩]
def state13 : List Endpoint := [⟨467, true, (2107/15625)⟩, ⟨456, true, (169523/1000000)⟩, ⟨36, true, (120423/1000000)⟩, ⟨369, true, (38461/200000)⟩, ⟨126, true, (199391/1000000)⟩, ⟨469, true, (5643/25000)⟩, ⟨127, true, (180517/1000000)⟩, ⟨17, true, (9163/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨467, true, (2107/15625)⟩, ⟨456, true, (169523/1000000)⟩, ⟨36, true, (120423/1000000)⟩, ⟨369, true, (38461/200000)⟩, ⟨126, true, (199391/1000000)⟩, ⟨469, true, (5643/25000)⟩, ⟨127, true, (180517/1000000)⟩, ⟨17, true, (9163/50000)⟩, ⟨145, true, (35093/250000)⟩, ⟨148, true, (14299/125000)⟩, ⟨278, true, (320907/1000000)⟩, ⟨237, true, (8263/25000)⟩, ⟨89, true, (198951/500000)⟩, ⟨146, false, (91161/200000)⟩, ⟨357, false, (623431/1000000)⟩, ⟨16, true, (25523/125000)⟩, ⟨168, false, (443357/1000000)⟩, ⟨69, false, (36939/100000)⟩, ⟨149, true, (18801/125000)⟩, ⟨69, true, (80399/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 18, 19, 22, 26, 29, 34, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 18, [45, 18, 34, 50, 3, 41, 13], ⟨379, true, (156521/1000000)⟩⟩, ⟨.polynomial 19, [67, 39, 62, 54, 66, 1, 24], ⟨67, true, (3281/31250)⟩⟩, ⟨.polynomial 21, [62, 61, 3], ⟨45, true, (355523/1000000)⟩⟩, ⟨.polynomial 23, [34, 10, 44], ⟨47, false, (476729/1000000)⟩⟩, ⟨.polynomial 46, [64, 23, 9], ⟨49, true, (239759/500000)⟩⟩, ⟨.polynomial 50, [20, 22, 42], ⟨19, true, (56897/500000)⟩⟩, ⟨.polynomial 27, [29, 12, 47], ⟨247, false, (301489/500000)⟩⟩, ⟨.polynomial 28, [53, 6, 43], ⟨139, true, (342521/1000000)⟩⟩]
def state14 : List Endpoint := [⟨139, true, (342521/1000000)⟩, ⟨247, false, (301489/500000)⟩, ⟨19, true, (56897/500000)⟩, ⟨49, true, (239759/500000)⟩, ⟨47, false, (476729/1000000)⟩, ⟨45, true, (355523/1000000)⟩, ⟨67, true, (3281/31250)⟩, ⟨379, true, (156521/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 29, [49, 8, 46], ⟨146, true, (20053/62500)⟩⟩, ⟨.polynomial 32, [20, 2], ⟨234, true, (16963/125000)⟩⟩, ⟨.polynomial 33, [47, 23], ⟨149, true, (154689/1000000)⟩⟩, ⟨.polynomial 34, [48, 27], ⟨189, true, (39521/250000)⟩⟩, ⟨.polynomial 47, [20], ⟨134, false, (214907/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [46, 60, 28, 15, 25, 57, 1], ⟨689, true, (147839/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [45, 5, 29, 74, 45], ⟨16, false, (339141/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [46, 6, 30, 75, 45, 9], ⟨69, false, (181987/500000)⟩⟩]
def state15 : List Endpoint := [⟨69, false, (181987/500000)⟩, ⟨16, false, (339141/1000000)⟩, ⟨689, true, (147839/1000000)⟩, ⟨134, false, (214907/250000)⟩, ⟨189, true, (39521/250000)⟩, ⟨149, true, (154689/1000000)⟩, ⟨234, true, (16963/125000)⟩, ⟨146, true, (20053/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,4, false⟩, [47, 7, 31, 76, 82, 71], ⟨246, true, (2409/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,8, false⟩, [48, 8, 32, 77, 45, 26], ⟨168, false, (84957/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [14, 18, 16, 78, 85, 8, 29], ⟨236, true, (7437/50000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,8, false⟩, [15, 19, 17, 79, 82, 73, 29], ⟨268, true, (137459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [43, 11, 24, 3, 43], ⟨246, false, (11133/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [14, 21, 74, 4, 86, 82, 28], ⟨16, true, (208773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, true⟩, [15, 22, 75, 5, 48, 73, 36], ⟨356, false, (146169/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [36, 61, 23, 64, 84, 1], ⟨17, true, (46049/250000)⟩⟩]
def state16 : List Endpoint := [⟨17, true, (46049/250000)⟩, ⟨356, false, (146169/250000)⟩, ⟨16, true, (208773/1000000)⟩, ⟨246, false, (11133/31250)⟩, ⟨268, true, (137459/1000000)⟩, ⟨236, true, (7437/50000)⟩, ⟨168, false, (84957/200000)⟩, ⟨246, true, (2409/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [37, 62, 24, 65, 47, 3], ⟨247, false, (591513/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [38, 63, 25, 66, 76, 47, 2], ⟨357, false, (612919/1000000)⟩⟩, ⟨.polynomial 0, [57, 86, 4], ⟨146, false, (28201/62500)⟩⟩, ⟨.polynomial 1, [58, 3, 68], ⟨47, false, (475793/1000000)⟩⟩, ⟨.polynomial 37, [85, 47, 14], ⟨89, true, (401637/1000000)⟩⟩, ⟨.polynomial 38, [10, 33, 76], ⟨123, true, (441131/1000000)⟩⟩, ⟨.polynomial 39, [11, 83, 75], ⟨237, true, (16737/50000)⟩⟩, ⟨.polynomial 40, [14, 84, 31], ⟨247, true, (47753/125000)⟩⟩]
def state17 : List Endpoint := [⟨247, true, (47753/125000)⟩, ⟨237, true, (16737/50000)⟩, ⟨123, true, (441131/1000000)⟩, ⟨89, true, (401637/1000000)⟩, ⟨47, false, (475793/1000000)⟩, ⟨146, false, (28201/62500)⟩, ⟨357, false, (612919/1000000)⟩, ⟨247, false, (591513/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 41, [85, 12, 67], ⟨278, true, (323459/1000000)⟩⟩, ⟨.polynomial 6, [95, 42, 94, 82, 20], ⟨48, true, (108511/1000000)⟩⟩, ⟨.polynomial 7, [95, 77, 0, 42, 66], ⟨148, true, (57807/500000)⟩⟩, ⟨.polynomial 42, [32, 24, 96, 77, 65], ⟨145, true, (7121/50000)⟩⟩, ⟨.polynomial 51, [26, 1, 91, 85, 23], ⟨248, true, (23333/250000)⟩⟩, ⟨.polynomial 9, [98, 75, 15, 78, 10], ⟨17, true, (18607/100000)⟩⟩, ⟨.polynomial 10, [93, 76, 42, 79, 11], ⟨127, true, (23017/125000)⟩⟩, ⟨.polynomial 43, [99, 76, 58, 30, 24], ⟨469, true, (28579/125000)⟩⟩]
def state18 : List Endpoint := [⟨469, true, (28579/125000)⟩, ⟨127, true, (23017/125000)⟩, ⟨17, true, (18607/100000)⟩, ⟨248, true, (23333/250000)⟩, ⟨145, true, (7121/50000)⟩, ⟨148, true, (57807/500000)⟩, ⟨48, true, (108511/1000000)⟩, ⟨278, true, (323459/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨469, true, (28579/125000)⟩, ⟨127, true, (23017/125000)⟩, ⟨17, true, (18607/100000)⟩, ⟨248, true, (23333/250000)⟩, ⟨145, true, (7121/50000)⟩, ⟨148, true, (57807/500000)⟩, ⟨278, true, (323459/1000000)⟩, ⟨247, true, (47753/125000)⟩, ⟨237, true, (16737/50000)⟩, ⟨123, true, (441131/1000000)⟩, ⟨89, true, (401637/1000000)⟩, ⟨47, false, (475793/1000000)⟩, ⟨146, false, (28201/62500)⟩, ⟨357, false, (612919/1000000)⟩, ⟨247, false, (591513/1000000)⟩, ⟨16, true, (208773/1000000)⟩, ⟨168, false, (84957/200000)⟩, ⟨246, true, (2409/15625)⟩, ⟨69, false, (181987/500000)⟩, ⟨149, true, (154689/1000000)⟩, ⟨234, true, (16963/125000)⟩, ⟨139, true, (342521/1000000)⟩, ⟨49, true, (239759/500000)⟩, ⟨45, true, (355523/1000000)⟩, ⟨69, true, (80399/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 22, 23, 24, 29, 30, 32, 35, 37, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 12, [43, 70, 58, 65, 1, 64, 11], ⟨126, true, (25381/125000)⟩⟩, ⟨.polynomial 13, [53, 23, 43, 67, 22, 65, 37], ⟨369, true, (19461/100000)⟩⟩, ⟨.polynomial 49, [22, 17, 57, 70, 11, 66, 30], ⟨36, true, (62081/500000)⟩⟩, ⟨.polynomial 15, [26, 55, 66, 58, 67, 56, 41], ⟨456, true, (169707/1000000)⟩⟩, ⟨.polynomial 16, [21, 55, 62, 59, 11, 56, 34], ⟨467, true, (135361/1000000)⟩⟩, ⟨.polynomial 18, [55, 24, 44, 60, 3, 51, 17], ⟨379, true, (15947/100000)⟩⟩, ⟨.polynomial 19, [76, 49, 71, 64, 75, 1, 34], ⟨67, true, (52523/500000)⟩⟩, ⟨.polynomial 21, [71, 70, 3], ⟨45, true, (355707/1000000)⟩⟩]
def state19 : List Endpoint := [⟨45, true, (355707/1000000)⟩, ⟨67, true, (52523/500000)⟩, ⟨379, true, (15947/100000)⟩, ⟨467, true, (135361/1000000)⟩, ⟨456, true, (169707/1000000)⟩, ⟨36, true, (62081/500000)⟩, ⟨369, true, (19461/100000)⟩, ⟨126, true, (25381/125000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [44, 10, 54], ⟨47, false, (473919/1000000)⟩⟩, ⟨.polynomial 46, [73, 33, 9], ⟨49, true, (48243/100000)⟩⟩, ⟨.polynomial 50, [25, 28, 52], ⟨19, true, (123799/1000000)⟩⟩, ⟨.polynomial 28, [62, 5, 52], ⟨139, true, (34547/100000)⟩⟩, ⟨.polynomial 29, [58, 7, 55], ⟨146, true, (321361/1000000)⟩⟩, ⟨.polynomial 32, [21, 27], ⟨234, true, (35297/250000)⟩⟩, ⟨.polynomial 33, [56, 26], ⟨149, true, (155941/1000000)⟩⟩, ⟨.polynomial 34, [57, 31], ⟨189, true, (163149/1000000)⟩⟩]
def state20 : List Endpoint := [⟨189, true, (163149/1000000)⟩, ⟨149, true, (155941/1000000)⟩, ⟨234, true, (35297/250000)⟩, ⟨146, true, (321361/1000000)⟩, ⟨139, true, (34547/100000)⟩, ⟨19, true, (123799/1000000)⟩, ⟨49, true, (48243/100000)⟩, ⟨47, false, (473919/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 47, [20], ⟨134, false, (42879/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [55, 69, 32, 14, 27, 66, 1], ⟨689, true, (149687/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [54, 5, 33, 82, 54], ⟨16, false, (84657/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [55, 6, 34, 83, 54, 8], ⟨69, false, (181083/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,4, false⟩, [56, 7, 35, 84, 90, 79], ⟨246, true, (30857/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,8, false⟩, [57, 8, 36, 85, 54, 26], ⟨168, false, (10479/25000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [13, 17, 15, 86, 93, 8, 30], ⟨236, true, (151119/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,8, false⟩, [14, 18, 16, 87, 90, 26, 29], ⟨268, true, (138297/1000000)⟩⟩]
def state21 : List Endpoint := [⟨268, true, (138297/1000000)⟩, ⟨236, true, (151119/1000000)⟩, ⟨168, false, (10479/25000)⟩, ⟨246, true, (30857/200000)⟩, ⟨69, false, (181083/500000)⟩, ⟨16, false, (84657/250000)⟩, ⟨689, true, (149687/1000000)⟩, ⟨134, false, (42879/50000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [52, 11, 23, 3, 52], ⟨246, false, (176043/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [39, 20, 83, 4, 94, 90, 27], ⟨16, true, (211767/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, true⟩, [40, 21, 84, 5, 57, 82, 39], ⟨356, false, (72331/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [39, 70, 22, 73, 92, 1], ⟨17, true, (186687/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [40, 71, 23, 74, 56, 3], ⟨247, false, (117551/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [41, 72, 24, 75, 85, 56, 2], ⟨357, false, (152249/250000)⟩⟩, ⟨.polynomial 0, [66, 94, 4], ⟨146, false, (224111/500000)⟩⟩, ⟨.polynomial 1, [67, 3, 77], ⟨47, false, (236651/500000)⟩⟩]
def state22 : List Endpoint := [⟨47, false, (236651/500000)⟩, ⟨146, false, (224111/500000)⟩, ⟨357, false, (152249/250000)⟩, ⟨247, false, (117551/200000)⟩, ⟨17, true, (186687/1000000)⟩, ⟨356, false, (72331/125000)⟩, ⟨16, true, (211767/1000000)⟩, ⟨246, false, (176043/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨47, false, (236651/500000)⟩, ⟨146, false, (224111/500000)⟩, ⟨357, false, (152249/250000)⟩, ⟨247, false, (117551/200000)⟩, ⟨16, true, (211767/1000000)⟩, ⟨268, true, (138297/1000000)⟩, ⟨236, true, (151119/1000000)⟩, ⟨168, false, (10479/25000)⟩, ⟨246, true, (30857/200000)⟩, ⟨69, false, (181083/500000)⟩, ⟨16, false, (84657/250000)⟩, ⟨689, true, (149687/1000000)⟩, ⟨134, false, (42879/50000)⟩, ⟨149, true, (155941/1000000)⟩, ⟨234, true, (35297/250000)⟩, ⟨146, true, (321361/1000000)⟩, ⟨139, true, (34547/100000)⟩, ⟨49, true, (48243/100000)⟩, ⟨45, true, (355707/1000000)⟩, ⟨467, true, (135361/1000000)⟩, ⟨126, true, (25381/125000)⟩, ⟨145, true, (7121/50000)⟩, ⟨148, true, (57807/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 27, 31, 36, 37, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 37, [60, 23, 11], ⟨89, true, (80697/200000)⟩⟩, ⟨.polynomial 38, [7, 21, 52], ⟨123, true, (447167/1000000)⟩⟩, ⟨.polynomial 39, [8, 59, 51], ⟨237, true, (337119/1000000)⟩⟩, ⟨.polynomial 40, [11, 60, 22], ⟨247, true, (191323/500000)⟩⟩, ⟨.polynomial 41, [61, 9, 43], ⟨278, true, (324297/1000000)⟩⟩, ⟨.polynomial 6, [70, 27, 69, 58, 17], ⟨48, true, (13641/125000)⟩⟩, ⟨.polynomial 7, [70, 53, 0, 27, 42], ⟨148, true, (116063/1000000)⟩⟩, ⟨.polynomial 42, [25, 20, 71, 53, 41], ⟨145, true, (17873/125000)⟩⟩]
def state23 : List Endpoint := [⟨145, true, (17873/125000)⟩, ⟨148, true, (116063/1000000)⟩, ⟨48, true, (13641/125000)⟩, ⟨278, true, (324297/1000000)⟩, ⟨247, true, (191323/500000)⟩, ⟨237, true, (337119/1000000)⟩, ⟨123, true, (447167/1000000)⟩, ⟨89, true, (80697/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 51, [22, 1, 66, 61, 20], ⟨248, true, (2949/31250)⟩⟩, ⟨.polynomial 9, [73, 51, 13, 54, 10], ⟨17, true, (93967/500000)⟩⟩, ⟨.polynomial 10, [68, 52, 30, 55, 11], ⟨127, true, (1489/8000)⟩⟩, ⟨.polynomial 43, [74, 52, 34, 26, 21], ⟨469, true, (114611/500000)⟩⟩, ⟨.polynomial 12, [54, 81, 69, 76, 1, 75, 12], ⟨126, true, (204507/1000000)⟩⟩, ⟨.polynomial 13, [64, 30, 54, 78, 29, 76, 48], ⟨369, true, (97667/500000)⟩⟩, ⟨.polynomial 49, [28, 18, 68, 81, 12, 77, 41], ⟨36, true, (126591/1000000)⟩⟩, ⟨.polynomial 15, [33, 66, 77, 69, 78, 67, 52], ⟨456, true, (169733/1000000)⟩⟩]
def state24 : List Endpoint := [⟨456, true, (169733/1000000)⟩, ⟨36, true, (126591/1000000)⟩, ⟨369, true, (97667/500000)⟩, ⟨126, true, (204507/1000000)⟩, ⟨469, true, (114611/500000)⟩, ⟨127, true, (1489/8000)⟩, ⟨17, true, (93967/500000)⟩, ⟨248, true, (2949/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 16, [24, 66, 73, 70, 12, 67, 45], ⟨467, true, (16933/125000)⟩⟩, ⟨.polynomial 18, [66, 30, 55, 71, 3, 62, 18], ⟨379, true, (32189/200000)⟩⟩, ⟨.polynomial 19, [87, 60, 82, 75, 86, 1, 45], ⟨67, true, (105057/1000000)⟩⟩, ⟨.polynomial 21, [82, 81, 3], ⟨45, true, (355733/1000000)⟩⟩, ⟨.polynomial 23, [55, 10, 65], ⟨47, false, (94411/200000)⟩⟩, ⟨.polynomial 46, [84, 44, 9], ⟨49, true, (24151/50000)⟩⟩, ⟨.polynomial 50, [26, 31, 63], ⟨19, true, (128601/1000000)⟩⟩, ⟨.polynomial 28, [73, 5, 63], ⟨139, true, (69389/200000)⟩⟩]
def state25 : List Endpoint := [⟨139, true, (69389/200000)⟩, ⟨19, true, (128601/1000000)⟩, ⟨49, true, (24151/50000)⟩, ⟨47, false, (94411/200000)⟩, ⟨45, true, (355733/1000000)⟩, ⟨67, true, (105057/1000000)⟩, ⟨379, true, (32189/200000)⟩, ⟨467, true, (16933/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 29, [69, 7, 66], ⟨146, true, (40183/125000)⟩⟩, ⟨.polynomial 32, [22, 28], ⟨234, true, (14343/100000)⟩⟩, ⟨.polynomial 33, [67, 27], ⟨149, true, (156757/1000000)⟩⟩, ⟨.polynomial 34, [68, 34], ⟨189, true, (164683/1000000)⟩⟩, ⟨.polynomial 47, [20], ⟨134, false, (107127/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [66, 80, 33, 14, 28, 77, 1], ⟨689, true, (301/2000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [65, 5, 34, 93, 65], ⟨16, false, (13541/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [66, 6, 35, 94, 65, 8], ⟨69, false, (180729/500000)⟩⟩]
def state26 : List Endpoint := [⟨69, false, (180729/500000)⟩, ⟨16, false, (13541/40000)⟩, ⟨689, true, (301/2000)⟩, ⟨134, false, (107127/125000)⟩, ⟨189, true, (164683/1000000)⟩, ⟨149, true, (156757/1000000)⟩, ⟨234, true, (14343/100000)⟩, ⟨146, true, (40183/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,4, false⟩, [67, 7, 36, 95, 101, 90], ⟨246, true, (154307/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,8, false⟩, [68, 8, 37, 96, 65, 26], ⟨168, false, (415581/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [13, 17, 15, 97, 104, 8, 31], ⟨236, true, (152317/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,8, false⟩, [14, 18, 16, 98, 101, 26, 30], ⟨268, true, (17359/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [63, 11, 23, 3, 63], ⟨246, false, (87631/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [40, 20, 94, 4, 105, 101, 27], ⟨16, true, (213019/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, true⟩, [41, 21, 95, 5, 68, 93, 40], ⟨356, false, (288249/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [40, 81, 22, 84, 103, 1], ⟨17, true, (94097/500000)⟩⟩]
def state27 : List Endpoint := [⟨17, true, (94097/500000)⟩, ⟨356, false, (288249/500000)⟩, ⟨16, true, (213019/1000000)⟩, ⟨246, false, (87631/250000)⟩, ⟨268, true, (17359/125000)⟩, ⟨236, true, (152317/1000000)⟩, ⟨168, false, (415581/1000000)⟩, ⟨246, true, (154307/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨17, true, (94097/500000)⟩, ⟨356, false, (288249/500000)⟩, ⟨16, true, (213019/1000000)⟩, ⟨246, false, (87631/250000)⟩, ⟨268, true, (17359/125000)⟩, ⟨236, true, (152317/1000000)⟩, ⟨168, false, (415581/1000000)⟩, ⟨246, true, (154307/1000000)⟩, ⟨69, false, (180729/500000)⟩, ⟨16, false, (13541/40000)⟩, ⟨689, true, (301/2000)⟩, ⟨134, false, (107127/125000)⟩, ⟨149, true, (156757/1000000)⟩, ⟨234, true, (14343/100000)⟩, ⟨146, true, (40183/125000)⟩, ⟨139, true, (69389/200000)⟩, ⟨49, true, (24151/50000)⟩, ⟨45, true, (355733/1000000)⟩, ⟨467, true, (16933/125000)⟩, ⟨126, true, (204507/1000000)⟩, ⟨145, true, (17873/125000)⟩, ⟨148, true, (116063/1000000)⟩, ⟨146, false, (224111/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 23, 27, 32, 33, 41, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [22, 42, 18, 45, 27, 3], ⟨247, false, (292751/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [23, 43, 19, 46, 56, 27, 2], ⟨357, false, (606763/1000000)⟩⟩, ⟨.polynomial 0, [37, 65, 4], ⟨146, false, (44697/100000)⟩⟩, ⟨.polynomial 1, [38, 3, 48], ⟨47, false, (94359/200000)⟩⟩, ⟨.polynomial 37, [64, 27, 14], ⟨89, true, (202149/500000)⟩⟩, ⟨.polynomial 38, [10, 24, 56], ⟨123, true, (14057/31250)⟩⟩, ⟨.polynomial 39, [11, 63, 55], ⟨237, true, (338317/1000000)⟩⟩, ⟨.polynomial 40, [14, 64, 25], ⟨247, true, (382771/1000000)⟩⟩]
def state28 : List Endpoint := [⟨247, true, (382771/1000000)⟩, ⟨237, true, (338317/1000000)⟩, ⟨123, true, (14057/31250)⟩, ⟨89, true, (202149/500000)⟩, ⟨47, false, (94359/200000)⟩, ⟨146, false, (44697/100000)⟩, ⟨357, false, (606763/1000000)⟩, ⟨247, false, (292751/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [65, 12, 47], ⟨278, true, (40609/125000)⟩⟩, ⟨.polynomial 6, [74, 30, 73, 62, 20], ⟨48, true, (109331/1000000)⟩⟩, ⟨.polynomial 7, [74, 57, 0, 30, 46], ⟨148, true, (23239/200000)⟩⟩, ⟨.polynomial 42, [28, 23, 75, 57, 45], ⟨145, true, (28667/200000)⟩⟩, ⟨.polynomial 51, [25, 1, 70, 65, 23], ⟨248, true, (23689/250000)⟩⟩, ⟨.polynomial 9, [77, 55, 15, 58, 10], ⟨17, true, (188721/1000000)⟩⟩, ⟨.polynomial 10, [72, 56, 33, 59, 11], ⟨127, true, (3739/20000)⟩⟩, ⟨.polynomial 43, [78, 56, 38, 29, 24], ⟨469, true, (229341/1000000)⟩⟩]
def state29 : List Endpoint := [⟨469, true, (229341/1000000)⟩, ⟨127, true, (3739/20000)⟩, ⟨17, true, (188721/1000000)⟩, ⟨248, true, (23689/250000)⟩, ⟨145, true, (28667/200000)⟩, ⟨148, true, (23239/200000)⟩, ⟨48, true, (109331/1000000)⟩, ⟨278, true, (40609/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 12, [58, 85, 73, 80, 1, 79, 12], ⟨126, true, (205323/1000000)⟩⟩, ⟨.polynomial 13, [68, 33, 58, 82, 32, 80, 52], ⟨369, true, (195589/1000000)⟩⟩, ⟨.polynomial 49, [31, 20, 72, 85, 12, 81, 45], ⟨36, true, (127619/1000000)⟩⟩, ⟨.polynomial 15, [36, 70, 81, 73, 82, 71, 56], ⟨456, true, (169737/1000000)⟩⟩, ⟨.polynomial 16, [27, 70, 77, 74, 12, 71, 49], ⟨467, true, (27097/200000)⟩⟩, ⟨.polynomial 18, [70, 33, 59, 75, 3, 66, 18], ⟨379, true, (161619/1000000)⟩⟩, ⟨.polynomial 19, [91, 64, 86, 79, 90, 1, 49], ⟨67, true, (105059/1000000)⟩⟩, ⟨.polynomial 21, [86, 85, 3], ⟨45, true, (355737/1000000)⟩⟩]
def state30 : List Endpoint := [⟨45, true, (355737/1000000)⟩, ⟨67, true, (105059/1000000)⟩, ⟨379, true, (161619/1000000)⟩, ⟨467, true, (27097/200000)⟩, ⟨456, true, (169737/1000000)⟩, ⟨36, true, (127619/1000000)⟩, ⟨369, true, (195589/1000000)⟩, ⟨126, true, (205323/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 23, [59, 10, 69], ⟨47, false, (117817/250000)⟩⟩, ⟨.polynomial 46, [88, 48, 9], ⟨49, true, (483139/1000000)⟩⟩, ⟨.polynomial 50, [28, 34, 67], ⟨19, true, (130561/1000000)⟩⟩, ⟨.polynomial 28, [77, 5, 67], ⟨139, true, (347619/1000000)⟩⟩, ⟨.polynomial 29, [73, 7, 70], ⟨146, true, (64297/200000)⟩⟩, ⟨.polynomial 32, [22, 28], ⟨234, true, (28937/200000)⟩⟩, ⟨.polynomial 33, [71, 27], ⟨149, true, (157099/1000000)⟩⟩, ⟨.polynomial 34, [72, 37], ⟨189, true, (165659/1000000)⟩⟩]
def state31 : List Endpoint := [⟨189, true, (165659/1000000)⟩, ⟨149, true, (157099/1000000)⟩, ⟨234, true, (28937/200000)⟩, ⟨146, true, (64297/200000)⟩, ⟨139, true, (347619/1000000)⟩, ⟨19, true, (130561/1000000)⟩, ⟨49, true, (483139/1000000)⟩, ⟨47, false, (117817/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 47, [20], ⟨134, false, (171333/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [70, 84, 35, 14, 28, 81, 1], ⟨689, true, (30183/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [69, 5, 36, 97, 69], ⟨16, false, (42313/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [70, 6, 37, 98, 69, 8], ⟨69, false, (361193/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 2,4, false⟩, [71, 7, 38, 99, 105, 94], ⟨246, true, (19289/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,8, false⟩, [72, 8, 39, 100, 69, 26], ⟨168, false, (207049/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [13, 17, 15, 101, 108, 8, 31], ⟨236, true, (38233/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,8, false⟩, [14, 18, 16, 102, 105, 26, 30], ⟨268, true, (139149/1000000)⟩⟩]
def state32 : List Endpoint := [⟨268, true, (139149/1000000)⟩, ⟨236, true, (38233/250000)⟩, ⟨168, false, (207049/500000)⟩, ⟨246, true, (19289/125000)⟩, ⟨69, false, (361193/1000000)⟩, ⟨16, false, (42313/125000)⟩, ⟨689, true, (30183/200000)⟩, ⟨134, false, (171333/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨268, true, (139149/1000000)⟩, ⟨236, true, (38233/250000)⟩, ⟨168, false, (207049/500000)⟩, ⟨246, true, (19289/125000)⟩, ⟨69, false, (361193/1000000)⟩, ⟨16, false, (42313/125000)⟩, ⟨689, true, (30183/200000)⟩, ⟨134, false, (171333/200000)⟩, ⟨149, true, (157099/1000000)⟩, ⟨234, true, (28937/200000)⟩, ⟨146, true, (64297/200000)⟩, ⟨139, true, (347619/1000000)⟩, ⟨49, true, (483139/1000000)⟩, ⟨45, true, (355737/1000000)⟩, ⟨467, true, (27097/200000)⟩, ⟨126, true, (205323/1000000)⟩, ⟨17, true, (188721/1000000)⟩, ⟨145, true, (28667/200000)⟩, ⟨148, true, (23239/200000)⟩, ⟨146, false, (44697/100000)⟩, ⟨357, false, (606763/1000000)⟩, ⟨247, false, (292751/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 16, 19, 23, 26, 28, 29, 37, 38, 39, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [26, 10, 15, 3, 26], ⟨246, false, (349687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [22, 15, 57, 4, 68, 64, 17], ⟨16, true, (213689/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, true⟩, [23, 16, 58, 5, 31, 56, 22], ⟨356, false, (57523/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [22, 44, 17, 47, 66, 1], ⟨17, true, (9443/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [23, 45, 18, 48, 30, 3], ⟨247, false, (584513/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [24, 46, 19, 49, 59, 30, 2], ⟨357, false, (37859/62500)⟩⟩, ⟨.polynomial 0, [40, 68, 4], ⟨146, false, (4463/10000)⟩⟩, ⟨.polynomial 1, [41, 3, 51], ⟨47, false, (471129/1000000)⟩⟩]
def state33 : List Endpoint := [⟨47, false, (471129/1000000)⟩, ⟨146, false, (4463/10000)⟩, ⟨357, false, (37859/62500)⟩, ⟨247, false, (584513/1000000)⟩, ⟨17, true, (9443/50000)⟩, ⟨356, false, (57523/100000)⟩, ⟨16, true, (213689/1000000)⟩, ⟨246, false, (349687/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 37, [67, 30, 14], ⟨89, true, (404713/1000000)⟩⟩, ⟨.polynomial 38, [10, 24, 59], ⟨123, true, (90251/200000)⟩⟩, ⟨.polynomial 39, [11, 66, 58], ⟨237, true, (84733/250000)⟩⟩, ⟨.polynomial 40, [14, 67, 25], ⟨247, true, (382797/1000000)⟩⟩, ⟨.polynomial 41, [68, 12, 50], ⟨278, true, (325149/1000000)⟩⟩, ⟨.polynomial 6, [77, 31, 76, 65, 20], ⟨48, true, (21883/200000)⟩⟩, ⟨.polynomial 7, [77, 60, 0, 31, 49], ⟨148, true, (29067/250000)⟩⟩, ⟨.polynomial 42, [28, 23, 78, 60, 48], ⟨145, true, (143481/1000000)⟩⟩]
def state34 : List Endpoint := [⟨145, true, (143481/1000000)⟩, ⟨148, true, (29067/250000)⟩, ⟨48, true, (21883/200000)⟩, ⟨278, true, (325149/1000000)⟩, ⟨247, true, (382797/1000000)⟩, ⟨237, true, (84733/250000)⟩, ⟨123, true, (90251/200000)⟩, ⟨89, true, (404713/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 51, [25, 1, 73, 68, 23], ⟨248, true, (94977/1000000)⟩⟩, ⟨.polynomial 9, [80, 58, 15, 61, 10], ⟨17, true, (23643/125000)⟩⟩, ⟨.polynomial 10, [75, 59, 33, 62, 11], ⟨127, true, (937/5000)⟩⟩, ⟨.polynomial 43, [81, 59, 41, 29, 24], ⟨469, true, (45873/200000)⟩⟩, ⟨.polynomial 12, [61, 88, 76, 83, 1, 82, 12], ⟨126, true, (102851/500000)⟩⟩, ⟨.polynomial 13, [71, 33, 61, 85, 32, 83, 55], ⟨369, true, (195687/1000000)⟩⟩, ⟨.polynomial 49, [31, 20, 75, 88, 12, 84, 48], ⟨36, true, (128187/1000000)⟩⟩, ⟨.polynomial 15, [36, 73, 84, 76, 85, 74, 59], ⟨456, true, (84869/500000)⟩⟩]
def state35 : List Endpoint := [⟨456, true, (84869/500000)⟩, ⟨36, true, (128187/1000000)⟩, ⟨369, true, (195687/1000000)⟩, ⟨126, true, (102851/500000)⟩, ⟨469, true, (45873/200000)⟩, ⟨127, true, (937/5000)⟩, ⟨17, true, (23643/125000)⟩, ⟨248, true, (94977/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 16, [27, 73, 80, 77, 12, 74, 52], ⟨467, true, (13549/100000)⟩⟩, ⟨.polynomial 18, [73, 33, 62, 78, 3, 69, 18], ⟨379, true, (161953/1000000)⟩⟩, ⟨.polynomial 19, [94, 67, 89, 82, 93, 1, 52], ⟨67, true, (5253/50000)⟩⟩, ⟨.polynomial 21, [89, 88, 3], ⟨45, true, (177869/500000)⟩⟩, ⟨.polynomial 23, [62, 10, 72], ⟨47, false, (94169/200000)⟩⟩, ⟨.polynomial 46, [91, 51, 9], ⟨49, true, (483163/1000000)⟩⟩, ⟨.polynomial 50, [28, 34, 70], ⟨19, true, (16437/125000)⟩⟩, ⟨.polynomial 28, [80, 5, 70], ⟨139, true, (347953/1000000)⟩⟩]
def state36 : List Endpoint := [⟨139, true, (347953/1000000)⟩, ⟨19, true, (16437/125000)⟩, ⟨49, true, (483163/1000000)⟩, ⟨47, false, (94169/200000)⟩, ⟨45, true, (177869/500000)⟩, ⟨67, true, (5253/50000)⟩, ⟨379, true, (161953/1000000)⟩, ⟨467, true, (13549/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨139, true, (347953/1000000)⟩, ⟨19, true, (16437/125000)⟩, ⟨49, true, (483163/1000000)⟩, ⟨47, false, (94169/200000)⟩, ⟨45, true, (177869/500000)⟩, ⟨67, true, (5253/50000)⟩, ⟨467, true, (13549/100000)⟩, ⟨456, true, (84869/500000)⟩, ⟨36, true, (128187/1000000)⟩, ⟨126, true, (102851/500000)⟩, ⟨17, true, (23643/125000)⟩, ⟨248, true, (94977/1000000)⟩, ⟨145, true, (143481/1000000)⟩, ⟨148, true, (29067/250000)⟩, ⟨278, true, (325149/1000000)⟩, ⟨237, true, (84733/250000)⟩, ⟨89, true, (404713/1000000)⟩, ⟨146, false, (4463/10000)⟩, ⟨357, false, (37859/62500)⟩, ⟨247, false, (584513/1000000)⟩, ⟨16, true, (213689/1000000)⟩, ⟨168, false, (207049/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14, 15, 16, 17, 19, 21, 23, 25, 26, 27, 30, 34, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 29, [44, 6, 41], ⟨146, true, (32149/100000)⟩⟩, ⟨.polynomial 32, [16, 20], ⟨234, true, (5811/40000)⟩⟩, ⟨.polynomial 33, [42, 19], ⟨149, true, (157281/1000000)⟩⟩, ⟨.polynomial 34, [43, 24], ⟨189, true, (10379/62500)⟩⟩, ⟨.polynomial 47, [16], ⟨134, false, (856519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [41, 55, 25, 13, 21, 52, 1], ⟨689, true, (75557/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [40, 5, 26, 66, 40], ⟨16, false, (338499/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [41, 6, 27, 67, 40, 8], ⟨69, false, (22567/62500)⟩⟩]
def state37 : List Endpoint := [⟨69, false, (22567/62500)⟩, ⟨16, false, (338499/1000000)⟩, ⟨689, true, (75557/500000)⟩, ⟨134, false, (856519/1000000)⟩, ⟨189, true, (10379/62500)⟩, ⟨149, true, (157281/1000000)⟩, ⟨234, true, (5811/40000)⟩, ⟨146, true, (32149/100000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 2,4, false⟩, [42, 7, 28, 68, 74, 64], ⟨246, true, (154313/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,8, false⟩, [43, 8, 29, 69, 40, 22], ⟨168, false, (51663/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [44, 9, 30, 70, 40, 33], ⟨169, false, (443791/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [14, 17, 16, 71, 78, 9, 26], ⟨236, true, (153239/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,8, false⟩, [15, 18, 17, 72, 75, 23, 26], ⟨268, true, (69647/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [39, 12, 22, 4, 39], ⟨246, false, (349303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [33, 20, 69, 5, 79, 75, 24], ⟨16, true, (42801/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, true⟩, [34, 21, 70, 6, 44, 68, 33], ⟨356, false, (28733/50000)⟩⟩]
def state38 : List Endpoint := [⟨356, false, (28733/50000)⟩, ⟨16, true, (42801/200000)⟩, ⟨246, false, (349303/1000000)⟩, ⟨268, true, (69647/500000)⟩, ⟨236, true, (153239/1000000)⟩, ⟨169, false, (443791/1000000)⟩, ⟨168, false, (51663/125000)⟩, ⟨246, true, (154313/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [33, 57, 22, 60, 77, 1], ⟨17, true, (18921/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [34, 58, 23, 61, 43, 3], ⟨247, false, (116799/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [35, 59, 24, 62, 71, 43, 2], ⟨357, false, (302609/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,1, false⟩, [8, 56, 58, 60, 12, 49], ⟨17, false, (161347/500000)⟩⟩, ⟨.polynomial 0, [54, 80, 5], ⟨146, false, (13937/31250)⟩⟩, ⟨.polynomial 1, [55, 4, 65], ⟨47, false, (470779/1000000)⟩⟩, ⟨.polynomial 37, [80, 44, 16], ⟨89, true, (25307/62500)⟩⟩, ⟨.polynomial 38, [11, 32, 73], ⟨123, true, (451941/1000000)⟩⟩]
def state39 : List Endpoint := [⟨123, true, (451941/1000000)⟩, ⟨89, true, (25307/62500)⟩, ⟨47, false, (470779/1000000)⟩, ⟨146, false, (13937/31250)⟩, ⟨17, false, (161347/500000)⟩, ⟨357, false, (302609/500000)⟩, ⟨247, false, (116799/200000)⟩, ⟨17, true, (18921/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 39, [12, 79, 72], ⟨237, true, (339239/1000000)⟩⟩, ⟨.polynomial 40, [16, 80, 31], ⟨247, true, (382803/1000000)⟩⟩, ⟨.polynomial 41, [81, 13, 64], ⟨278, true, (162647/500000)⟩⟩, ⟨.polynomial 6, [89, 40, 88, 78, 22], ⟨48, true, (21891/200000)⟩⟩, ⟨.polynomial 7, [89, 74, 0, 40, 63], ⟨148, true, (116299/1000000)⟩⟩, ⟨.polynomial 42, [33, 26, 90, 74, 62], ⟨145, true, (71779/500000)⟩⟩, ⟨.polynomial 51, [28, 1, 86, 81, 25], ⟨248, true, (95079/1000000)⟩⟩, ⟨.polynomial 9, [92, 72, 16, 75, 10], ⟨17, true, (5917/31250)⟩⟩]
def state40 : List Endpoint := [⟨17, true, (5917/31250)⟩, ⟨248, true, (95079/1000000)⟩, ⟨145, true, (71779/500000)⟩, ⟨148, true, (116299/1000000)⟩, ⟨48, true, (21891/200000)⟩, ⟨278, true, (162647/500000)⟩, ⟨247, true, (382803/1000000)⟩, ⟨237, true, (339239/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 10, [88, 73, 41, 76, 11], ⟨127, true, (46903/250000)⟩⟩, ⟨.polynomial 43, [93, 73, 55, 32, 26], ⟨469, true, (229371/1000000)⟩⟩, ⟨.polynomial 12, [75, 100, 89, 95, 1, 94, 12], ⟨126, true, (205897/1000000)⟩⟩, ⟨.polynomial 13, [85, 37, 75, 97, 35, 95, 69], ⟨369, true, (195731/1000000)⟩⟩, ⟨.polynomial 49, [34, 21, 88, 100, 12, 96, 62], ⟨36, true, (16057/125000)⟩⟩, ⟨.polynomial 16, [28, 86, 92, 89, 11, 87, 65], ⟨467, true, (135491/1000000)⟩⟩, ⟨.polynomial 18, [86, 35, 75, 90, 2, 82, 17], ⟨379, true, (32423/200000)⟩⟩, ⟨.polynomial 23, [73, 7, 83], ⟨47, false, (94129/200000)⟩⟩]
def state41 : List Endpoint := [⟨47, false, (94129/200000)⟩, ⟨379, true, (32423/200000)⟩, ⟨467, true, (135491/1000000)⟩, ⟨36, true, (16057/125000)⟩, ⟨369, true, (195731/1000000)⟩, ⟨126, true, (205897/1000000)⟩, ⟨469, true, (229371/1000000)⟩, ⟨127, true, (46903/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨47, false, (94129/200000)⟩, ⟨379, true, (32423/200000)⟩, ⟨467, true, (135491/1000000)⟩, ⟨36, true, (16057/125000)⟩, ⟨126, true, (205897/1000000)⟩, ⟨469, true, (229371/1000000)⟩, ⟨17, true, (5917/31250)⟩, ⟨248, true, (95079/1000000)⟩, ⟨145, true, (71779/500000)⟩, ⟨148, true, (116299/1000000)⟩, ⟨278, true, (162647/500000)⟩, ⟨237, true, (339239/1000000)⟩, ⟨89, true, (25307/62500)⟩, ⟨146, false, (13937/31250)⟩, ⟨17, false, (161347/500000)⟩, ⟨357, false, (302609/500000)⟩, ⟨247, false, (116799/200000)⟩, ⟨16, true, (42801/200000)⟩, ⟨169, false, (443791/1000000)⟩, ⟨168, false, (51663/125000)⟩, ⟨246, true, (154313/1000000)⟩, ⟨69, false, (22567/62500)⟩, ⟨45, true, (177869/500000)⟩, ⟨67, true, (5253/50000)⟩, ⟨456, true, (84869/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 13, 15, 17, 19, 20, 21, 22, 25, 29, 30, 31, 32, 44, 45, 47, 62, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 45, [60, 23, 2], ⟨47, true, (333551/1000000)⟩⟩, ⟨.polynomial 46, [61, 26, 6], ⟨49, true, (483169/1000000)⟩⟩, ⟨.polynomial 50, [19, 23, 42], ⟨19, true, (131933/1000000)⟩⟩, ⟨.polynomial 28, [52, 4, 42], ⟨139, true, (69623/200000)⟩⟩, ⟨.polynomial 29, [48, 6, 45], ⟨146, true, (321491/1000000)⟩⟩, ⟨.polynomial 32, [16, 21], ⟨234, true, (145579/1000000)⟩⟩, ⟨.polynomial 33, [46, 19], ⟨149, true, (19671/125000)⟩⟩, ⟨.polynomial 34, [47, 26], ⟨189, true, (4157/25000)⟩⟩]
def state42 : List Endpoint := [⟨189, true, (4157/25000)⟩, ⟨149, true, (19671/125000)⟩, ⟨234, true, (145579/1000000)⟩, ⟨146, true, (321491/1000000)⟩, ⟨139, true, (69623/200000)⟩, ⟨19, true, (131933/1000000)⟩, ⟨49, true, (483169/1000000)⟩, ⟨47, true, (333551/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 47, [16], ⟨134, false, (428221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [45, 59, 26, 12, 21, 56, 1], ⟨689, true, (75607/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,1, false⟩, [44, 5, 27, 70, 44], ⟨16, false, (169249/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [45, 6, 28, 71, 44, 8], ⟨69, false, (361017/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,8, false⟩, [46, 7, 29, 72, 43, 21], ⟨168, false, (41293/100000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [13, 15, 36, 73, 80, 7, 24], ⟨236, true, (76697/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,8, false⟩, [14, 16, 37, 74, 77, 21, 24], ⟨268, true, (27873/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [43, 10, 19, 35, 43], ⟨246, false, (349107/1000000)⟩⟩]
def state43 : List Endpoint := [⟨246, false, (349107/1000000)⟩, ⟨268, true, (27873/200000)⟩, ⟨236, true, (76697/500000)⟩, ⟨168, false, (41293/100000)⟩, ⟨69, false, (361017/1000000)⟩, ⟨16, false, (169249/500000)⟩, ⟨689, true, (75607/500000)⟩, ⟨134, false, (428221/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [32, 18, 71, 36, 81, 77, 22], ⟨16, true, (42833/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, true⟩, [33, 19, 72, 37, 47, 70, 32], ⟨356, false, (287181/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [31, 59, 20, 62, 79, 1], ⟨17, true, (189377/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [32, 60, 21, 63, 47, 3], ⟨247, false, (291873/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [33, 61, 22, 64, 73, 47, 2], ⟨357, false, (151241/250000)⟩⟩, ⟨.polynomial 0, [55, 81, 4], ⟨146, false, (6966/15625)⟩⟩, ⟨.polynomial 1, [56, 3, 66], ⟨47, false, (117653/250000)⟩⟩, ⟨.polynomial 37, [81, 48, 13], ⟨89, true, (101253/250000)⟩⟩]
def state44 : List Endpoint := [⟨89, true, (101253/250000)⟩, ⟨47, false, (117653/250000)⟩, ⟨146, false, (6966/15625)⟩, ⟨357, false, (151241/250000)⟩, ⟨247, false, (291873/500000)⟩, ⟨17, true, (189377/1000000)⟩, ⟨356, false, (287181/500000)⟩, ⟨16, true, (42833/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 38, [10, 28, 74], ⟨123, true, (452291/1000000)⟩⟩, ⟨.polynomial 39, [11, 80, 73], ⟨237, true, (169697/500000)⟩⟩, ⟨.polynomial 41, [81, 11, 64], ⟨278, true, (65073/200000)⟩⟩, ⟨.polynomial 6, [89, 36, 88, 78, 18], ⟨48, true, (54737/500000)⟩⟩, ⟨.polynomial 7, [89, 74, 0, 36, 63], ⟨148, true, (23263/200000)⟩⟩, ⟨.polynomial 51, [23, 0, 85, 80, 20], ⟨248, true, (95131/1000000)⟩⟩, ⟨.polynomial 9, [91, 71, 13, 74, 8], ⟨17, true, (37889/200000)⟩⟩, ⟨.polynomial 10, [87, 72, 35, 75, 9], ⟨127, true, (4693/25000)⟩⟩]
def state45 : List Endpoint := [⟨127, true, (4693/25000)⟩, ⟨17, true, (37889/200000)⟩, ⟨248, true, (95131/1000000)⟩, ⟨148, true, (23263/200000)⟩, ⟨48, true, (54737/500000)⟩, ⟨278, true, (65073/200000)⟩, ⟨237, true, (169697/500000)⟩, ⟨123, true, (452291/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨127, true, (4693/25000)⟩, ⟨17, true, (37889/200000)⟩, ⟨248, true, (95131/1000000)⟩, ⟨278, true, (65073/200000)⟩, ⟨237, true, (169697/500000)⟩, ⟨123, true, (452291/1000000)⟩, ⟨89, true, (101253/250000)⟩, ⟨47, false, (117653/250000)⟩, ⟨146, false, (6966/15625)⟩, ⟨357, false, (151241/250000)⟩, ⟨247, false, (291873/500000)⟩, ⟨16, true, (42833/200000)⟩, ⟨168, false, (41293/100000)⟩, ⟨69, false, (361017/1000000)⟩, ⟨16, false, (169249/500000)⟩, ⟨149, true, (19671/125000)⟩, ⟨234, true, (145579/1000000)⟩, ⟨146, true, (321491/1000000)⟩, ⟨139, true, (69623/200000)⟩, ⟨49, true, (483169/1000000)⟩, ⟨47, true, (333551/1000000)⟩, ⟨467, true, (135491/1000000)⟩, ⟨17, false, (161347/500000)⟩, ⟨169, false, (443791/1000000)⟩, ⟨246, true, (154313/1000000)⟩, ⟨45, true, (177869/500000)⟩, ⟨67, true, (5253/50000)⟩, ⟨456, true, (84869/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 15, 19, 20, 21, 25, 26, 27, 28, 30, 31, 34, 46, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 43, [59, 40, 28, 17, 14], ⟨469, true, (57343/250000)⟩⟩, ⟨.polynomial 12, [42, 66, 55, 61, 1, 60, 8], ⟨126, true, (25749/125000)⟩⟩, ⟨.polynomial 13, [51, 21, 42, 63, 20, 61, 38], ⟨369, true, (24469/125000)⟩⟩, ⟨.polynomial 49, [19, 14, 54, 66, 8, 62, 34], ⟨36, true, (64297/500000)⟩⟩, ⟨.polynomial 18, [51, 19, 42, 55, 1, 48, 12], ⟨379, true, (40549/250000)⟩⟩, ⟨.polynomial 23, [41, 6, 49], ⟨47, false, (29409/62500)⟩⟩, ⟨.polynomial 46, [65, 34, 5], ⟨49, true, (48317/100000)⟩⟩, ⟨.polynomial 50, [18, 20, 47], ⟨19, true, (33037/250000)⟩⟩]
def state46 : List Endpoint := [⟨19, true, (33037/250000)⟩, ⟨49, true, (48317/100000)⟩, ⟨47, false, (29409/62500)⟩, ⟨379, true, (40549/250000)⟩, ⟨36, true, (64297/500000)⟩, ⟨369, true, (24469/125000)⟩, ⟨126, true, (25749/125000)⟩, ⟨469, true, (57343/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 52, [39, 6, 25], ⟨246, false, (87253/250000)⟩⟩, ⟨.polynomial 28, [57, 4, 48], ⟨139, true, (87049/250000)⟩⟩, ⟨.polynomial 32, [14, 20], ⟨234, true, (2277/15625)⟩⟩, ⟨.polynomial 33, [51, 19], ⟨149, true, (157411/1000000)⟩⟩, ⟨.polynomial 34, [52, 24], ⟨189, true, (83191/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [50, 62, 24, 9, 19, 59, 0], ⟨689, true, (151263/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [50, 31, 25, 73, 49, 6], ⟨69, false, (36099/100000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [9, 36, 41, 74, 81, 4, 19], ⟨236, true, (15347/100000)⟩⟩]
def state47 : List Endpoint := [⟨236, true, (15347/100000)⟩, ⟨69, false, (36099/100000)⟩, ⟨689, true, (151263/1000000)⟩, ⟨189, true, (83191/500000)⟩, ⟨149, true, (157411/1000000)⟩, ⟨234, true, (2277/15625)⟩, ⟨139, true, (87049/250000)⟩, ⟨246, false, (87253/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 2,8, false⟩, [10, 37, 42, 75, 78, 18, 19], ⟨268, true, (139401/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [27, 38, 71, 41, 81, 77, 18], ⟨16, true, (53561/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, true⟩, [28, 39, 72, 42, 51, 70, 27], ⟨356, false, (574219/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [27, 60, 40, 63, 79, 1], ⟨17, true, (189461/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [28, 61, 41, 64, 51, 11], ⟨247, false, (291811/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [29, 62, 42, 65, 73, 51, 2], ⟨357, false, (604837/1000000)⟩⟩, ⟨.polynomial 0, [58, 81, 4], ⟨146, false, (89149/200000)⟩⟩, ⟨.polynomial 1, [59, 3, 67], ⟨47, false, (7352/15625)⟩⟩]
def state48 : List Endpoint := [⟨47, false, (7352/15625)⟩, ⟨146, false, (89149/200000)⟩, ⟨357, false, (604837/1000000)⟩, ⟨247, false, (291811/500000)⟩, ⟨17, true, (189461/1000000)⟩, ⟨356, false, (574219/1000000)⟩, ⟨16, true, (53561/250000)⟩, ⟨268, true, (139401/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 53, [82, 4, 67], ⟨15, true, (375461/1000000)⟩⟩, ⟨.polynomial 38, [9, 23, 74], ⟨123, true, (226231/500000)⟩⟩, ⟨.polynomial 39, [10, 80, 73], ⟨237, true, (33947/100000)⟩⟩, ⟨.polynomial 54, [10, 80, 13], ⟨289, true, (23979/62500)⟩⟩, ⟨.polynomial 55, [5, 72, 69], ⟨467, false, (51949/200000)⟩⟩, ⟨.polynomial 56, [54, 71, 4, 74, 58], ⟨59, true, (118143/1000000)⟩⟩, ⟨.polynomial 9, [90, 71, 12, 74, 7], ⟨17, true, (37899/200000)⟩⟩, ⟨.polynomial 10, [86, 72, 29, 75, 8], ⟨127, true, (187773/1000000)⟩⟩]
def state49 : List Endpoint := [⟨127, true, (187773/1000000)⟩, ⟨17, true, (37899/200000)⟩, ⟨59, true, (118143/1000000)⟩, ⟨467, false, (51949/200000)⟩, ⟨289, true, (23979/62500)⟩, ⟨237, true, (33947/100000)⟩, ⟨123, true, (226231/500000)⟩, ⟨15, true, (375461/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨127, true, (187773/1000000)⟩, ⟨17, true, (37899/200000)⟩, ⟨59, true, (118143/1000000)⟩, ⟨467, false, (51949/200000)⟩, ⟨289, true, (23979/62500)⟩, ⟨237, true, (33947/100000)⟩, ⟨123, true, (226231/500000)⟩, ⟨47, false, (7352/15625)⟩, ⟨146, false, (89149/200000)⟩, ⟨357, false, (604837/1000000)⟩, ⟨247, false, (291811/500000)⟩, ⟨16, true, (53561/250000)⟩, ⟨268, true, (139401/1000000)⟩, ⟨236, true, (15347/100000)⟩, ⟨69, false, (36099/100000)⟩, ⟨149, true, (157411/1000000)⟩, ⟨234, true, (2277/15625)⟩, ⟨139, true, (87049/250000)⟩, ⟨49, true, (48317/100000)⟩, ⟨16, false, (169249/500000)⟩, ⟨146, true, (321491/1000000)⟩, ⟨47, true, (333551/1000000)⟩, ⟨467, true, (135491/1000000)⟩, ⟨17, false, (161347/500000)⟩, ⟨169, false, (443791/1000000)⟩, ⟨246, true, (154313/1000000)⟩, ⟨67, true, (5253/50000)⟩, ⟨456, true, (84869/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 17, 20, 21, 22, 25, 46, 49, 52, 53, 54, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 12, [38, 60, 51, 56, 0, 55, 7], ⟨126, true, (206039/1000000)⟩⟩, ⟨.polynomial 13, [47, 19, 38, 58, 18, 56, 35], ⟨369, true, (97881/500000)⟩⟩, ⟨.polynomial 49, [18, 13, 50, 60, 8, 57, 32], ⟨36, true, (128661/1000000)⟩⟩, ⟨.polynomial 18, [47, 18, 38, 51, 1, 44, 11], ⟨379, true, (40559/250000)⟩⟩, ⟨.polynomial 57, [56, 41, 47, 3, 8, 50, 35], ⟨168, true, (107291/1000000)⟩⟩, ⟨.polynomial 58, [2, 16, 51], ⟨13, true, (87181/200000)⟩⟩, ⟨.polynomial 59, [3, 34, 4], ⟨39, true, (485221/1000000)⟩⟩, ⟨.polynomial 23, [41, 8, 48], ⟨47, false, (235247/500000)⟩⟩]
def state50 : List Endpoint := [⟨47, false, (235247/500000)⟩, ⟨39, true, (485221/1000000)⟩, ⟨13, true, (87181/200000)⟩, ⟨168, true, (107291/1000000)⟩, ⟨379, true, (40559/250000)⟩, ⟨36, true, (128661/1000000)⟩, ⟨369, true, (97881/500000)⟩, ⟨126, true, (206039/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 60, [62, 9, 48], ⟨15, true, (75099/200000)⟩⟩, ⟨.polynomial 24, [20, 62, 4], ⟨18, true, (82907/200000)⟩⟩, ⟨.polynomial 50, [21, 24, 47], ⟨19, true, (66127/500000)⟩⟩, ⟨.polynomial 61, [24, 10, 57], ⟨123, true, (452509/1000000)⟩⟩, ⟨.polynomial 62, [25, 62, 10], ⟨239, true, (55279/125000)⟩⟩, ⟨.polynomial 63, [12, 25, 8], ⟨128, true, (452731/1000000)⟩⟩, ⟨.polynomial 28, [59, 10, 50], ⟨139, true, (87059/250000)⟩⟩, ⟨.polynomial 32, [20, 25], ⟨234, true, (72901/500000)⟩⟩]
def state51 : List Endpoint := [⟨234, true, (72901/500000)⟩, ⟨139, true, (87059/250000)⟩, ⟨128, true, (452731/1000000)⟩, ⟨239, true, (55279/125000)⟩, ⟨123, true, (452509/1000000)⟩, ⟨19, true, (66127/500000)⟩, ⟨18, true, (82907/200000)⟩, ⟨15, true, (75099/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 33, [53, 24], ⟨149, true, (157433/1000000)⟩⟩, ⟨.polynomial 64, [44, 20], ⟨457, true, (1583/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,1, true⟩, [52, 38, 29, 73, 51, 47], ⟨156, false, (27723/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [53, 39, 30, 74, 21, 61, 58], ⟨569, true, (51867/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [54, 61, 21, 41, 22, 62, 59], ⟨579, true, (19221/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 2,3, false⟩, [13, 43, 47, 76, 82, 5, 26], ⟨236, true, (38377/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [32, 44, 73, 47, 81, 78, 23], ⟨16, true, (214283/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, true⟩, [33, 45, 74, 48, 55, 72, 32], ⟨356, false, (574147/1000000)⟩⟩]
def state52 : List Endpoint := [⟨356, false, (574147/1000000)⟩, ⟨16, true, (214283/1000000)⟩, ⟨236, true, (38377/250000)⟩, ⟨579, true, (19221/200000)⟩, ⟨569, true, (51867/500000)⟩, ⟨156, false, (27723/50000)⟩, ⟨457, true, (1583/12500)⟩, ⟨149, true, (157433/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨356, false, (574147/1000000)⟩, ⟨16, true, (214283/1000000)⟩, ⟨236, true, (38377/250000)⟩, ⟨579, true, (19221/200000)⟩, ⟨569, true, (51867/500000)⟩, ⟨156, false, (27723/50000)⟩, ⟨457, true, (1583/12500)⟩, ⟨149, true, (157433/1000000)⟩, ⟨139, true, (87059/250000)⟩, ⟨128, true, (452731/1000000)⟩, ⟨239, true, (55279/125000)⟩, ⟨123, true, (452509/1000000)⟩, ⟨19, true, (66127/500000)⟩, ⟨18, true, (82907/200000)⟩, ⟨15, true, (75099/200000)⟩, ⟨39, true, (485221/1000000)⟩, ⟨13, true, (87181/200000)⟩, ⟨379, true, (40559/250000)⟩, ⟨126, true, (206039/1000000)⟩, ⟨237, true, (33947/100000)⟩, ⟨146, false, (89149/200000)⟩, ⟨49, true, (48317/100000)⟩, ⟨16, false, (169249/500000)⟩, ⟨47, true, (333551/1000000)⟩, ⟨467, true, (135491/1000000)⟩, ⟨17, false, (161347/500000)⟩, ⟨169, false, (443791/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 23, 29, 32, 42, 43, 45, 46, 47, 48, 59, 60, 61, 62, 63, 64, 65, 70, 71, 76, 78, 79, 80, 83, 85] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [20, 30, 24, 33, 39, 1], ⟨17, true, (189503/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,1, true⟩, [27, 28, 29, 31, 6, 32], ⟨157, false, (75647/250000)⟩⟩]
def state53 : List Endpoint := [⟨157, false, (75647/250000)⟩, ⟨17, true, (189503/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-485221/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-87181/200000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-82907/200000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-48317/100000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-75099/200000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-66127/500000),[])]
def factor7 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-55279/125000),[])]
def factor8 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-452509/1000000),[])]
def factor9 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-452731/1000000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-87059/250000),[])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-157433/1000000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-38377/250000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-51867/500000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor17 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-214283/1000000),[])]
def factor18 : Polynomial := [(-1,[5, 6]), (1,[0, 6]), ((169249/500000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-206039/1000000),[])]
def factor21 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-33947/100000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((10917/12500),[]), (1,[3, 8])]
def factor23 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-19221/200000),[])]
def factor24 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-189503/1000000),[])]
def factor25 : Polynomial := [(-1,[5, 8]), (1,[0, 8]), ((161347/500000),[])]
def factor26 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8]), ((75647/250000),[])]
def factor28 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-40559/250000),[])]
def factor29 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-333551/1000000),[])]
def factor35 : Polynomial := [(1,[2]),(-1,[4])]
def factor36 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (3,9,1,6) [7] false
end CoordinateRelation41
def factor41 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 13]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation42
def terms : SignedPoly := earSupportTerms (5,9,1,6,3) true (323761/250000)
end CoordinateRelation42
def factor42 : Polynomial := [((574147/1000000),[4, 13]), ((720897/1000000),[2, 13]), ((-574147/1000000),[12]), ((-720897/1000000),[2]), ((-323761/250000),[6, 13]), ((323761/250000),[6]), ((323761/250000),[7, 12]), ((-323761/250000),[4, 7])]
def factor43 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (485221/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((485221/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (87181/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((87181/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (82907/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((82907/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (48317/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((48317/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (75099/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((75099/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (66127/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((66127/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (55279/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((55279/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (452509/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((452509/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (452731/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((452731/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (87059/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((87059/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (157433/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((157433/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (38377/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((38377/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (51867/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((51867/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (214283/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((214283/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, false, (169249/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,6)) ≤ (((169249/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (206039/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((206039/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (33947/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((33947/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (1583/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((1583/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (19221/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((19221/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (189503/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((189503/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, false, (161347/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,7)) ≤ (((161347/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, false, (75647/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((75647/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (40559/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((40559/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (333551/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((333551/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,9,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 9 1 6 3 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,6) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨169, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.terms) hs (by decide +kernel) hr
    have hU := hb (⟨356, false, (574147/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((574147/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,9)) :=
      Bracket.read_sound (b := (3,5,9)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor42
    norm_num [CoordinateRelation42.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((15931/125000),(157701/1000000)), ((16051/125000),(326119/1000000)), ((739913/1000000),(34261/40000)), ((242571/500000),(193941/250000)), ((758609/1000000),(857419/1000000)), ((102681/125000),(2656/3125)), ((379873/1000000),(500443/1000000)), ((165407/500000),(221671/500000)), ((258681/1000000),(360207/1000000)), ((23113/40000),(770433/1000000)), ((225641/250000),1), ((12757/100000),(26137/62500)), ((237753/1000000),(336563/1000000)), ((979423/1000000),1)]

def box0 : Box := [((31/251),(36499/200000)), ((31/251),(31657/55000)), ((5789/10000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((163501/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((13763/25000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((2012/3125),1)]
def cutGroup0 : List Cut := [⟨0,13,true,(297997/500000)⟩, ⟨1,0,false,(379167/1000000)⟩, ⟨1,2,true,(5789/10000)⟩, ⟨1,5,true,(620833/1000000)⟩, ⟨2,10,true,(13763/25000)⟩, ⟨3,13,true,(2012/3125)⟩, ⟨4,0,false,(36499/200000)⟩, ⟨4,5,true,(163501/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(36499/200000)), ((31/251),(360223/1000000)), ((639777/1000000),(220/251)), ((23343/55000),(220/251)), ((498673/1000000),(220/251)), ((163501/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((4979/6250),1), ((31/251),(31657/55000)), ((23031/100000),(31657/55000)), ((2012/3125),1)]
def cutGroup1 : List Cut := [⟨5,4,true,(498673/1000000)⟩, ⟨6,12,true,(87819/500000)⟩, ⟨7,1,false,(434263/1000000)⟩, ⟨8,1,false,(360223/1000000)⟩, ⟨8,2,true,(639777/1000000)⟩, ⟨9,10,true,(279463/500000)⟩, ⟨10,10,true,(4979/6250)⟩, ⟨11,12,true,(23031/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(36499/200000)), ((31/251),(360223/1000000)), ((639777/1000000),(220/251)), ((23343/55000),(220/251)), ((739913/1000000),(220/251)), ((163501/200000),(856079/1000000)), ((2759/10000),(220/251)), ((40773/200000),(839467/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((4979/6250),1), ((31/251),(31657/55000)), ((23031/100000),(91723/250000)), ((485781/500000),1)]
def cutGroup2 : List Cut := [⟨12,13,true,(187171/250000)⟩, ⟨13,4,true,(739913/1000000)⟩, ⟨13,5,false,(856079/1000000)⟩, ⟨13,12,false,(91723/250000)⟩, ⟨13,13,true,(485781/500000)⟩, ⟨14,7,true,(40773/200000)⟩, ⟨15,7,false,(839467/1000000)⟩, ⟨16,6,true,(2759/10000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(36499/200000)), ((31/251),(360223/1000000)), ((639777/1000000),(220/251)), ((23343/55000),(220/251)), ((739913/1000000),(220/251)), ((163501/200000),(856079/1000000)), ((148601/500000),(26653/50000)), ((40773/200000),(464281/1000000)), ((31/251),(108877/125000)), ((45083/100000),(425637/500000)), ((4979/6250),1), ((31/251),(31657/55000)), ((23031/100000),(91723/250000)), ((485781/500000),1)]
def cutGroup3 : List Cut := [⟨16,7,false,(493039/1000000)⟩, ⟨17,6,true,(292507/1000000)⟩, ⟨18,6,false,(26653/50000)⟩, ⟨19,7,false,(464281/1000000)⟩, ⟨20,6,true,(148601/500000)⟩, ⟨21,9,true,(45083/100000)⟩, ⟨22,8,false,(108877/125000)⟩, ⟨23,9,false,(425637/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(36499/200000)), ((31/251),(360223/1000000)), ((639777/1000000),(220/251)), ((23343/55000),(220/251)), ((739913/1000000),(220/251)), ((163501/200000),(856079/1000000)), ((379873/1000000),(26653/50000)), ((40773/200000),(464281/1000000)), ((258681/1000000),(360207/1000000)), ((480451/1000000),(833417/1000000)), ((4979/6250),1), ((31/251),(31657/55000)), ((23031/100000),(91723/250000)), ((485781/500000),1)]
def cutGroup4 : List Cut := [⟨24,8,true,(258681/1000000)⟩, ⟨25,8,false,(127043/250000)⟩, ⟨26,9,false,(833417/1000000)⟩, ⟨27,9,true,(118089/250000)⟩, ⟨28,8,false,(94709/200000)⟩, ⟨29,6,true,(379873/1000000)⟩, ⟨29,8,false,(360207/1000000)⟩, ⟨30,9,true,(480451/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(36499/200000)), ((31/251),(360223/1000000)), ((739913/1000000),(857419/1000000)), ((240539/500000),(193941/250000)), ((739913/1000000),(220/251)), ((163501/200000),(856079/1000000)), ((379873/1000000),(26653/50000)), ((165407/500000),(464281/1000000)), ((258681/1000000),(360207/1000000)), ((534897/1000000),(770433/1000000)), ((4979/6250),1), ((31/251),(31657/55000)), ((23031/100000),(91723/250000)), ((485781/500000),1)]
def cutGroup5 : List Cut := [⟨31,9,false,(770433/1000000)⟩, ⟨32,9,true,(488291/1000000)⟩, ⟨33,3,false,(193941/250000)⟩, ⟨33,7,true,(165407/500000)⟩, ⟨34,9,true,(534897/1000000)⟩, ⟨35,2,true,(739913/1000000)⟩, ⟨36,2,false,(857419/1000000)⟩, ⟨36,3,true,(240539/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(36499/200000)), ((127713/1000000),(360223/1000000)), ((739913/1000000),(857419/1000000)), ((240539/500000),(193941/250000)), ((739913/1000000),(857419/1000000)), ((163501/200000),(851701/1000000)), ((379873/1000000),(500443/1000000)), ((165407/500000),(445771/1000000)), ((258681/1000000),(360207/1000000)), ((23113/40000),(770433/1000000)), ((4979/6250),1), ((31/251),(26137/62500)), ((23031/100000),(43477/125000)), ((485781/500000),1)]
def cutGroup6 : List Cut := [⟨36,11,false,(26137/62500)⟩, ⟨37,4,false,(857419/1000000)⟩, ⟨38,5,false,(851701/1000000)⟩, ⟨38,12,false,(43477/125000)⟩, ⟨39,1,true,(127713/1000000)⟩, ⟨40,9,true,(23113/40000)⟩, ⟨41,6,false,(500443/1000000)⟩, ⟨41,7,false,(445771/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((15931/125000),(157701/1000000)), ((16051/125000),(326119/1000000)), ((739913/1000000),(857419/1000000)), ((240539/500000),(193941/250000)), ((739913/1000000),(857419/1000000)), ((102681/125000),(851701/1000000)), ((379873/1000000),(500443/1000000)), ((165407/500000),(221671/500000)), ((258681/1000000),(360207/1000000)), ((23113/40000),(770433/1000000)), ((4979/6250),1), ((12757/100000),(26137/62500)), ((23031/100000),(43477/125000)), ((485781/500000),1)]
def cutGroup7 : List Cut := [⟨42,7,false,(221671/500000)⟩, ⟨43,0,true,(15931/125000)⟩, ⟨43,1,false,(43477/125000)⟩, ⟨44,1,true,(16051/125000)⟩, ⟨4,0,false,(157701/1000000)⟩, ⟨4,5,true,(102681/125000)⟩, ⟨45,11,true,(12757/100000)⟩, ⟨8,1,false,(326119/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨10,2,false,(34261/40000)⟩, ⟨10,3,true,(242571/500000)⟩, ⟨10,10,true,(225641/250000)⟩, ⟨11,12,true,(237753/1000000)⟩, ⟨13,4,true,(758609/1000000)⟩, ⟨13,5,false,(2656/3125)⟩, ⟨13,12,false,(336563/1000000)⟩, ⟨13,13,true,(979423/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor16.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor16 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6))) : False := by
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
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
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  exact coordinate_false p hs hstate53

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppp
