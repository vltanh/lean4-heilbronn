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

/-! The scalar contradiction of the BC/SH route rmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmpmp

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

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,4) true, Bracket.fact (3,7,5) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (2,7,5) false, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) false, Bracket.fact (0,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (0,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,3) true) :: (Bracket.fact (2,7,5) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .central false, .hull 3, .hull 6, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (4,6,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,8,9) true) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [[(1,[23]), (-1,[26]), (-1,[236]), (-1,[36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(1,[23, 136]), (-1,[13, 236]), (-1,[36, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,0,2,3,9⟩
def clause : Clause := [[(1,[26, 369]), (-1,[36, 269]), (-1,[69, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 1 0 2 3 6
def clause : Clause := [[(1,[23, 146]), (-1,[236, 14]), (-1,[36, 124]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 0 3 7 9
def clause : Clause := [[(1,[37, 149]), (-1,[379, 14]), (-1,[79, 134]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 3 5 7 9
def clause : Clause := [[(1,[357, 149]), (-1,[579, 134]), (-1,[379, 145]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 5 7 0 2 3 1
def clause : Clause := [[(-1,[23, 157]), (-1,[123, 57]), (1,[13, 257]), (-1,[12, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,0,2,4,6⟩
def clause : Clause := [[(1,[23, 346]), (-1,[34, 236]), (-1,[36, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(1,[23, 369]), (-1,[36, 239]), (-1,[39, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 0 6 2 3 4 9
def clause : Clause := [[(-1,[234, 69]), (-1,[349, 26]), (-1,[249, 36]), (1,[239, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(-1,[145, 679]), (1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,2,6,7⟩
def clause : Clause := [[(1,[23, 367]), (-1,[36, 237]), (-1,[37, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 2 4 0 3 5 9
def clause : Clause := [[(1,[35, 249]), (-1,[359, 24]), (-1,[59, 234]), (-1,[39, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    signed_clause hs C21.terms (by simpa [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C24.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C25.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 55, 44], ⟨26, false, (247407/1000000)⟩⟩, ⟨.polynomial 0, [19, 59, 56], ⟨236, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [62, 55, 61, 58, 19], ⟨13, true, (170017/1000000)⟩⟩, ⟨.polynomial 2, [63, 34, 59, 46, 16], ⟨235, true, (22731/200000)⟩⟩, ⟨.polynomial 3, [1, 48, 59, 49, 22], ⟨136, true, (96349/1000000)⟩⟩, ⟨.polynomial 4, [50, 39, 48, 40, 8], ⟨234, true, (11851/125000)⟩⟩, ⟨.polynomial 5, [62, 33, 57, 42, 17], ⟨359, true, (107143/1000000)⟩⟩, ⟨.polynomial 6, [4, 36, 60, 42, 11], ⟨14, true, (5913/31250)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (5913/31250)⟩, ⟨359, true, (107143/1000000)⟩, ⟨234, true, (11851/125000)⟩, ⟨136, true, (96349/1000000)⟩, ⟨235, true, (22731/200000)⟩, ⟨13, true, (170017/1000000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨26, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [49, 31, 48, 34, 9], ⟨127, true, (22731/200000)⟩⟩, ⟨.polynomial 8, [44, 32, 41, 35, 10], ⟨137, true, (137151/1000000)⟩⟩, ⟨.polynomial 9, [65, 47, 57, 54, 9], ⟨369, true, (69917/500000)⟩⟩, ⟨.polynomial 10, [5, 61, 46, 69, 52, 66, 19], ⟨46, true, (13297/100000)⟩⟩, ⟨.polynomial 11, [56, 4, 67, 53, 70, 47, 30], ⟨146, true, (27843/125000)⟩⟩, ⟨.polynomial 12, [43, 5, 59, 48, 67, 39, 13], ⟨37, true, (144227/1000000)⟩⟩, ⟨.polynomial 13, [33, 6, 60, 1, 61, 40, 14], ⟨67, true, (55821/500000)⟩⟩, ⟨.polynomial 14, [36, 50, 45, 44, 8, 41, 15], ⟨357, true, (65483/500000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (65483/500000)⟩, ⟨67, true, (55821/500000)⟩, ⟨37, true, (144227/1000000)⟩, ⟨146, true, (27843/125000)⟩, ⟨46, true, (13297/100000)⟩, ⟨369, true, (69917/500000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨127, true, (22731/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [76, 39, 61, 68, 75, 0, 30], ⟨257, true, (97083/1000000)⟩⟩, ⟨.polynomial 16, [3, 63, 47], ⟨39, true, (330227/1000000)⟩⟩, ⟨.polynomial 17, [3, 64, 37], ⟨69, true, (148821/500000)⟩⟩, ⟨.polynomial 18, [63, 58, 14], ⟨123, true, (282349/1000000)⟩⟩, ⟨.polynomial 19, [64, 57, 9], ⟨239, true, (162917/500000)⟩⟩, ⟨.polynomial 20, [4, 12, 44], ⟨125, true, (151869/500000)⟩⟩, ⟨.polynomial 21, [82], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 22, [76], ⟨13, true, (279/1000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨125, true, (151869/500000)⟩, ⟨239, true, (162917/500000)⟩, ⟨123, true, (282349/1000000)⟩, ⟨69, true, (148821/500000)⟩, ⟨39, true, (330227/1000000)⟩, ⟨257, true, (97083/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [53], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 24, [], ⟨19, false, (249/1000)⟩⟩, ⟨.polynomial 25, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, false⟩, [45, 71, 82, 85, 43, 39], ⟨69, false, (602633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [46, 72, 83, 86, 84, 24], ⟨356, true, (115459/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [47, 73, 84, 87, 5, 9], ⟨136, true, (120453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [48, 74, 85, 88, 12, 9], ⟨369, true, (140777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [49, 75, 86, 89, 23, 72, 66], ⟨146, true, (58031/200000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (58031/200000)⟩, ⟨369, true, (140777/1000000)⟩, ⟨136, true, (120453/1000000)⟩, ⟨356, true, (115459/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [50, 76, 87, 90, 81, 23, 22], ⟨167, true, (53453/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,9, false⟩, [51, 77, 88, 91, 7, 38, 35], ⟨169, false, (570819/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,6, true⟩, [43, 55, 80, 86, 89, 5, 3], ⟨367, true, (102897/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,3, true⟩, [7, 54, 81, 20, 53, 33, 42], ⟨237, false, (625647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [44, 6, 75, 80, 78, 72, 65], ⟨456, true, (152199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, true⟩, [45, 7, 76, 81, 43, 41], ⟨156, false, (186551/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 3, 76, 82, 97, 14, 87], ⟨16, true, (15081/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [41, 59, 69, 29, 75, 68, 66], ⟨457, true, (122181/1000000)⟩⟩]
def state4 : List Endpoint := [⟨457, true, (122181/1000000)⟩, ⟨16, true, (15081/125000)⟩, ⟨156, false, (186551/250000)⟩, ⟨456, true, (152199/1000000)⟩, ⟨237, false, (625647/1000000)⟩, ⟨367, true, (102897/1000000)⟩, ⟨169, false, (570819/1000000)⟩, ⟨167, true, (53453/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨457, true, (122181/1000000)⟩, ⟨16, true, (15081/125000)⟩, ⟨156, false, (186551/250000)⟩, ⟨456, true, (152199/1000000)⟩, ⟨169, false, (570819/1000000)⟩, ⟨167, true, (53453/500000)⟩, ⟨146, true, (58031/200000)⟩, ⟨369, true, (140777/1000000)⟩, ⟨136, true, (120453/1000000)⟩, ⟨356, true, (115459/1000000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨125, true, (151869/500000)⟩, ⟨69, true, (148821/500000)⟩, ⟨257, true, (97083/1000000)⟩, ⟨46, true, (13297/100000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨359, true, (107143/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 23, 28, 30, 33, 40, 41, 42, 44, 45, 46, 47, 48, 50, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 86, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [22, 38, 41, 0, 65, 64, 13], ⟨37, true, (2851/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [23, 39, 42, 1, 55, 16], ⟨127, true, (29413/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [23, 37, 41, 43, 20, 3, 18], ⟨67, true, (37809/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [7, 37, 38, 8, 49, 12, 23], ⟨357, true, (160189/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 38, 39, 9, 48, 7, 46], ⟨457, true, (33237/250000)⟩⟩, ⟨.polynomial 26, [65, 37], ⟨259, true, (154561/1000000)⟩⟩, ⟨.polynomial 27, [5, 63, 51], ⟨39, true, (4711/10000)⟩⟩, ⟨.polynomial 28, [4, 64, 41], ⟨69, true, (84309/250000)⟩⟩]
def state5 : List Endpoint := [⟨69, true, (84309/250000)⟩, ⟨39, true, (4711/10000)⟩, ⟨259, true, (154561/1000000)⟩, ⟨457, true, (33237/250000)⟩, ⟨357, true, (160189/1000000)⟩, ⟨67, true, (37809/250000)⟩, ⟨127, true, (29413/250000)⟩, ⟨37, true, (2851/10000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 29, [64, 61, 16], ⟨123, true, (306453/1000000)⟩⟩, ⟨.polynomial 30, [65, 60, 16], ⟨239, true, (326777/1000000)⟩⟩, ⟨.polynomial 31, [27, 8, 48], ⟨125, true, (61547/200000)⟩⟩, ⟨.polynomial 32, [6, 52, 49], ⟨145, true, (79737/250000)⟩⟩, ⟨.polynomial 33, [80, 66, 79, 26, 40], ⟨24, true, (21873/100000)⟩⟩, ⟨.polynomial 34, [81, 62, 26, 27, 41], ⟨34, true, (148679/500000)⟩⟩, ⟨.polynomial 35, [0, 70, 77, 28, 47], ⟨346, true, (61837/500000)⟩⟩, ⟨.polynomial 3, [28, 71, 78, 6, 48], ⟨136, true, (62813/500000)⟩⟩]
def state6 : List Endpoint := [⟨136, true, (62813/500000)⟩, ⟨346, true, (61837/500000)⟩, ⟨34, true, (148679/500000)⟩, ⟨24, true, (21873/100000)⟩, ⟨145, true, (79737/250000)⟩, ⟨125, true, (61547/200000)⟩, ⟨239, true, (326777/1000000)⟩, ⟨123, true, (306453/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [79, 6, 9, 72, 49], ⟨369, true, (171207/1000000)⟩⟩, ⟨.polynomial 37, [31, 63, 8, 67, 29], ⟨235, true, (27091/125000)⟩⟩, ⟨.polynomial 38, [32, 6, 72, 68, 30], ⟨245, true, (98061/500000)⟩⟩, ⟨.polynomial 39, [33, 59, 73, 66, 31], ⟨249, true, (5243/25000)⟩⟩, ⟨.polynomial 6, [33, 8, 82, 69, 44], ⟨14, true, (236623/1000000)⟩⟩, ⟨.polynomial 7, [75, 59, 10, 62, 43], ⟨127, true, (59149/500000)⟩⟩, ⟨.polynomial 40, [15, 64, 82, 69, 51], ⟨359, true, (5483/50000)⟩⟩, ⟨.polynomial 41, [16, 57, 80, 6, 33], ⟨379, true, (49561/500000)⟩⟩]
def state7 : List Endpoint := [⟨379, true, (49561/500000)⟩, ⟨359, true, (5483/50000)⟩, ⟨127, true, (59149/500000)⟩, ⟨14, true, (236623/1000000)⟩, ⟨249, true, (5243/25000)⟩, ⟨245, true, (98061/500000)⟩, ⟨235, true, (27091/125000)⟩, ⟨369, true, (171207/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [38, 16, 71, 90, 4, 87, 51], ⟨46, true, (86103/500000)⟩⟩, ⟨.polynomial 15, [93, 63, 16, 86, 92, 21, 55], ⟨257, true, (105069/1000000)⟩⟩, ⟨.polynomial 43, [14, 60, 32, 62, 29, 61, 28], ⟨479, true, (94881/1000000)⟩⟩, ⟨.polynomial 44, [95, 38, 55], ⟨13, false, (62999/100000)⟩⟩, ⟨.polynomial 16, [27, 85, 4], ⟨39, true, (238611/500000)⟩⟩, ⟨.polynomial 18, [85, 82, 13], ⟨123, true, (155813/500000)⟩⟩, ⟨.polynomial 19, [86, 81, 13], ⟨239, true, (357207/1000000)⟩⟩, ⟨.polynomial 20, [5, 9, 69], ⟨125, true, (316367/1000000)⟩⟩]
def state8 : List Endpoint := [⟨125, true, (316367/1000000)⟩, ⟨239, true, (357207/1000000)⟩, ⟨123, true, (155813/500000)⟩, ⟨39, true, (238611/500000)⟩, ⟨13, false, (62999/100000)⟩, ⟨479, true, (94881/1000000)⟩, ⟨257, true, (105069/1000000)⟩, ⟨46, true, (86103/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨125, true, (316367/1000000)⟩, ⟨239, true, (357207/1000000)⟩, ⟨123, true, (155813/500000)⟩, ⟨39, true, (238611/500000)⟩, ⟨13, false, (62999/100000)⟩, ⟨479, true, (94881/1000000)⟩, ⟨257, true, (105069/1000000)⟩, ⟨46, true, (86103/500000)⟩, ⟨359, true, (5483/50000)⟩, ⟨127, true, (59149/500000)⟩, ⟨14, true, (236623/1000000)⟩, ⟨245, true, (98061/500000)⟩, ⟨235, true, (27091/125000)⟩, ⟨346, true, (61837/500000)⟩, ⟨34, true, (148679/500000)⟩, ⟨24, true, (21873/100000)⟩, ⟨145, true, (79737/250000)⟩, ⟨69, true, (84309/250000)⟩, ⟨259, true, (154561/1000000)⟩, ⟨457, true, (33237/250000)⟩, ⟨67, true, (37809/250000)⟩, ⟨16, true, (15081/125000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 18, 19, 20, 24, 26, 27, 29, 33, 42, 45, 46, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 73, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [42, 5, 38], ⟨149, true, (280881/1000000)⟩⟩, ⟨.polynomial 23, [17], ⟨134, false, (170263/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [38, 57, 64, 66, 65, 14], ⟨356, true, (17197/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [39, 58, 65, 67, 26, 5], ⟨136, true, (7921/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [40, 59, 66, 68, 7, 5], ⟨369, true, (179051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [41, 60, 67, 69, 15, 58, 53], ⟨146, true, (9913/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [42, 61, 68, 70, 64, 15, 31], ⟨167, true, (53951/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [29, 44, 63, 27, 10, 2], ⟨379, true, (101277/1000000)⟩⟩]
def state9 : List Endpoint := [⟨379, true, (101277/1000000)⟩, ⟨167, true, (53951/500000)⟩, ⟨146, true, (9913/31250)⟩, ⟨369, true, (179051/1000000)⟩, ⟨136, true, (7921/62500)⟩, ⟨356, true, (17197/125000)⟩, ⟨134, false, (170263/250000)⟩, ⟨149, true, (280881/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [41, 4, 60, 63, 19, 57, 24], ⟨456, true, (16499/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, true⟩, [42, 5, 61, 64, 40, 38], ⟨156, false, (14917/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, false⟩, [43, 6, 62, 65, 40, 38], ⟨169, false, (1427/2500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [38, 52, 53, 30, 64, 11], ⟨127, true, (29923/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [38, 50, 17, 54, 26, 35, 15], ⟨37, true, (156997/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [39, 51, 18, 55, 20, 34, 30], ⟨67, true, (163973/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [40, 52, 19, 56, 27, 10, 9], ⟨367, true, (66563/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [4, 52, 53, 8, 60, 12, 23], ⟨357, true, (165491/1000000)⟩⟩]
def state10 : List Endpoint := [⟨357, true, (165491/1000000)⟩, ⟨367, true, (66563/500000)⟩, ⟨67, true, (163973/1000000)⟩, ⟨37, true, (156997/500000)⟩, ⟨127, true, (29923/250000)⟩, ⟨169, false, (1427/2500)⟩, ⟨156, false, (14917/20000)⟩, ⟨456, true, (16499/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [5, 53, 54, 9, 32, 7, 59], ⟨457, true, (70771/500000)⟩⟩, ⟨.polynomial 27, [4, 73, 9], ⟨39, true, (508271/1000000)⟩⟩, ⟨.polynomial 28, [4, 74, 55], ⟨69, true, (349973/1000000)⟩⟩, ⟨.polynomial 29, [74, 71, 15], ⟨123, true, (9773/31250)⟩⟩, ⟨.polynomial 46, [75, 71, 5], ⟨237, true, (159563/500000)⟩⟩, ⟨.polynomial 30, [76, 71, 16], ⟨239, true, (365051/1000000)⟩⟩, ⟨.polynomial 31, [28, 10, 63], ⟨125, true, (317761/1000000)⟩⟩, ⟨.polynomial 32, [6, 65, 64], ⟨145, true, (163771/500000)⟩⟩]
def state11 : List Endpoint := [⟨145, true, (163771/500000)⟩, ⟨125, true, (317761/1000000)⟩, ⟨239, true, (365051/1000000)⟩, ⟨237, true, (159563/500000)⟩, ⟨123, true, (9773/31250)⟩, ⟨69, true, (349973/1000000)⟩, ⟨39, true, (508271/1000000)⟩, ⟨457, true, (70771/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 3, [47, 79, 86, 4, 60], ⟨136, true, (63487/500000)⟩⟩, ⟨.polynomial 47, [87, 4, 12, 80, 61], ⟨367, true, (67927/500000)⟩⟩, ⟨.polynomial 36, [88, 4, 8, 81, 62], ⟨369, true, (46849/250000)⟩⟩, ⟨.polynomial 37, [51, 72, 7, 76, 25], ⟨235, true, (11529/50000)⟩⟩, ⟨.polynomial 38, [52, 4, 81, 77, 26], ⟨245, true, (211147/1000000)⟩⟩, ⟨.polynomial 39, [53, 28, 82, 75, 27], ⟨249, true, (27849/125000)⟩⟩, ⟨.polynomial 6, [53, 6, 91, 78, 59], ⟨14, true, (239359/1000000)⟩⟩, ⟨.polynomial 7, [84, 72, 8, 73, 58], ⟨127, true, (59959/500000)⟩⟩]
def state12 : List Endpoint := [⟨127, true, (59959/500000)⟩, ⟨14, true, (239359/1000000)⟩, ⟨249, true, (27849/125000)⟩, ⟨245, true, (211147/1000000)⟩, ⟨235, true, (11529/50000)⟩, ⟨369, true, (46849/250000)⟩, ⟨367, true, (67927/500000)⟩, ⟨136, true, (63487/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 40, [14, 75, 91, 78, 66], ⟨359, true, (113779/1000000)⟩⟩, ⟨.polynomial 41, [15, 70, 89, 6, 55], ⟨379, true, (107357/1000000)⟩⟩, ⟨.polynomial 42, [58, 15, 80, 98, 4, 96, 66], ⟨46, true, (8927/50000)⟩⟩, ⟨.polynomial 48, [2, 50, 94, 59, 17, 6, 70], ⟨249, true, (47929/200000)⟩⟩, ⟨.polynomial 15, [102, 77, 16, 96, 101, 20, 40], ⟨257, true, (55891/500000)⟩⟩, ⟨.polynomial 43, [13, 74, 31, 76, 28, 75, 27], ⟨479, true, (100967/1000000)⟩⟩, ⟨.polynomial 16, [25, 94, 4], ⟨39, true, (514351/1000000)⟩⟩, ⟨.polynomial 18, [94, 91, 14], ⟨123, true, (156487/500000)⟩⟩]
def state13 : List Endpoint := [⟨123, true, (156487/500000)⟩, ⟨39, true, (514351/1000000)⟩, ⟨479, true, (100967/1000000)⟩, ⟨257, true, (55891/500000)⟩, ⟨249, true, (47929/200000)⟩, ⟨46, true, (8927/50000)⟩, ⟨379, true, (107357/1000000)⟩, ⟨359, true, (113779/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨123, true, (156487/500000)⟩, ⟨39, true, (514351/1000000)⟩, ⟨479, true, (100967/1000000)⟩, ⟨257, true, (55891/500000)⟩, ⟨249, true, (47929/200000)⟩, ⟨46, true, (8927/50000)⟩, ⟨359, true, (113779/1000000)⟩, ⟨127, true, (59959/500000)⟩, ⟨14, true, (239359/1000000)⟩, ⟨245, true, (211147/1000000)⟩, ⟨235, true, (11529/50000)⟩, ⟨369, true, (46849/250000)⟩, ⟨367, true, (67927/500000)⟩, ⟨145, true, (163771/500000)⟩, ⟨69, true, (349973/1000000)⟩, ⟨457, true, (70771/500000)⟩, ⟨67, true, (163973/1000000)⟩, ⟨37, true, (156997/500000)⟩, ⟨13, false, (62999/100000)⟩, ⟨34, true, (148679/500000)⟩, ⟨24, true, (21873/100000)⟩, ⟨259, true, (154561/1000000)⟩, ⟨16, true, (15081/125000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 16, 21, 23, 26, 27, 44, 54, 55, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 49, [56, 52, 12], ⟨237, true, (160927/500000)⟩⟩, ⟨.polynomial 19, [57, 52, 12], ⟨239, true, (93349/250000)⟩⟩, ⟨.polynomial 20, [5, 9, 44], ⟨125, true, (3247/10000)⟩⟩, ⟨.polynomial 23, [16], ⟨134, false, (336229/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [41, 60, 67, 69, 68, 14], ⟨356, true, (140549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [42, 61, 68, 70, 29, 5], ⟨136, true, (5081/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [43, 62, 69, 71, 23, 5], ⟨367, true, (136439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [44, 63, 70, 72, 8, 5], ⟨369, true, (47623/250000)⟩⟩]
def state14 : List Endpoint := [⟨369, true, (47623/250000)⟩, ⟨367, true, (136439/1000000)⟩, ⟨136, true, (5081/40000)⟩, ⟨356, true, (140549/1000000)⟩, ⟨134, false, (336229/500000)⟩, ⟨125, true, (3247/10000)⟩, ⟨239, true, (93349/250000)⟩, ⟨237, true, (160927/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [45, 64, 71, 73, 16, 62, 57], ⟨146, true, (159389/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [46, 65, 72, 74, 68, 16, 35], ⟨167, true, (108249/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [33, 48, 67, 26, 11, 2], ⟨379, true, (108773/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [45, 5, 64, 67, 20, 61, 24], ⟨456, true, (42281/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, true⟩, [46, 6, 65, 68, 44, 42], ⟨156, false, (372917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, false⟩, [47, 7, 66, 69, 44, 42], ⟨169, false, (2283/4000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [42, 56, 57, 29, 68, 11], ⟨127, true, (121039/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [42, 54, 17, 58, 34, 39, 16], ⟨37, true, (319993/1000000)⟩⟩]
def state15 : List Endpoint := [⟨37, true, (319993/1000000)⟩, ⟨127, true, (121039/1000000)⟩, ⟨169, false, (2283/4000)⟩, ⟨156, false, (372917/500000)⟩, ⟨456, true, (42281/250000)⟩, ⟨379, true, (108773/1000000)⟩, ⟨167, true, (108249/1000000)⟩, ⟨146, true, (159389/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [43, 55, 18, 59, 21, 38, 30], ⟨67, true, (33411/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [3, 55, 56, 7, 63, 12, 23], ⟨357, true, (168757/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [4, 56, 57, 8, 31, 6, 62], ⟨457, true, (143621/1000000)⟩⟩, ⟨.polynomial 27, [3, 76, 8], ⟨39, true, (260883/500000)⟩⟩, ⟨.polynomial 28, [3, 77, 58], ⟨69, true, (70611/200000)⟩⟩, ⟨.polynomial 29, [77, 74, 15], ⟨123, true, (12521/40000)⟩⟩, ⟨.polynomial 46, [78, 74, 15], ⟨237, true, (322439/1000000)⟩⟩, ⟨.polynomial 30, [79, 74, 15], ⟨239, true, (94123/250000)⟩⟩]
def state16 : List Endpoint := [⟨239, true, (94123/250000)⟩, ⟨237, true, (322439/1000000)⟩, ⟨123, true, (12521/40000)⟩, ⟨69, true, (70611/200000)⟩, ⟨39, true, (260883/500000)⟩, ⟨457, true, (143621/1000000)⟩, ⟨357, true, (168757/1000000)⟩, ⟨67, true, (33411/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 31, [27, 9, 66], ⟨125, true, (325821/1000000)⟩⟩, ⟨.polynomial 32, [6, 68, 67], ⟨145, true, (329621/1000000)⟩⟩, ⟨.polynomial 3, [50, 82, 89, 4, 63], ⟨136, true, (31759/250000)⟩⟩, ⟨.polynomial 47, [90, 4, 11, 83, 64], ⟨367, true, (34463/250000)⟩⟩, ⟨.polynomial 36, [91, 4, 8, 84, 65], ⟨369, true, (192747/1000000)⟩⟩, ⟨.polynomial 37, [54, 75, 7, 79, 25], ⟨235, true, (11679/50000)⟩⟩, ⟨.polynomial 38, [55, 4, 84, 80, 26], ⟨245, true, (53677/250000)⟩⟩, ⟨.polynomial 6, [55, 5, 93, 80, 61], ⟨14, true, (12001/50000)⟩⟩]
def state17 : List Endpoint := [⟨14, true, (12001/50000)⟩, ⟨245, true, (53677/250000)⟩, ⟨235, true, (11679/50000)⟩, ⟨369, true, (192747/1000000)⟩, ⟨367, true, (34463/250000)⟩, ⟨136, true, (31759/250000)⟩, ⟨145, true, (329621/1000000)⟩, ⟨125, true, (325821/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 7, [86, 74, 7, 75, 60], ⟨127, true, (6061/50000)⟩⟩, ⟨.polynomial 40, [13, 77, 93, 80, 68], ⟨359, true, (57637/500000)⟩⟩, ⟨.polynomial 41, [14, 72, 91, 5, 57], ⟨379, true, (22053/200000)⟩⟩, ⟨.polynomial 42, [60, 14, 82, 100, 39, 98, 68], ⟨46, true, (181763/1000000)⟩⟩, ⟨.polynomial 48, [2, 56, 96, 61, 16, 5, 72], ⟨249, true, (245389/1000000)⟩⟩, ⟨.polynomial 15, [104, 79, 15, 98, 103, 19, 55], ⟨257, true, (112307/1000000)⟩⟩, ⟨.polynomial 43, [12, 76, 29, 78, 26, 77, 25], ⟨479, true, (101939/1000000)⟩⟩, ⟨.polynomial 16, [23, 96, 4], ⟨39, true, (261629/500000)⟩⟩]
def state18 : List Endpoint := [⟨39, true, (261629/500000)⟩, ⟨479, true, (101939/1000000)⟩, ⟨257, true, (112307/1000000)⟩, ⟨249, true, (245389/1000000)⟩, ⟨46, true, (181763/1000000)⟩, ⟨379, true, (22053/200000)⟩, ⟨359, true, (57637/500000)⟩, ⟨127, true, (6061/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨39, true, (261629/500000)⟩, ⟨479, true, (101939/1000000)⟩, ⟨257, true, (112307/1000000)⟩, ⟨249, true, (245389/1000000)⟩, ⟨46, true, (181763/1000000)⟩, ⟨359, true, (57637/500000)⟩, ⟨127, true, (6061/50000)⟩, ⟨14, true, (12001/50000)⟩, ⟨245, true, (53677/250000)⟩, ⟨235, true, (11679/50000)⟩, ⟨369, true, (192747/1000000)⟩, ⟨367, true, (34463/250000)⟩, ⟨136, true, (31759/250000)⟩, ⟨145, true, (329621/1000000)⟩, ⟨69, true, (70611/200000)⟩, ⟨457, true, (143621/1000000)⟩, ⟨67, true, (33411/200000)⟩, ⟨37, true, (319993/1000000)⟩, ⟨13, false, (62999/100000)⟩, ⟨34, true, (148679/500000)⟩, ⟨24, true, (21873/100000)⟩, ⟨259, true, (154561/1000000)⟩, ⟨16, true, (15081/125000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 21, 23, 24, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 18, [56, 53, 12], ⟨123, true, (78259/250000)⟩⟩, ⟨.polynomial 49, [57, 53, 12], ⟨237, true, (80963/250000)⟩⟩, ⟨.polynomial 19, [58, 53, 12], ⟨239, true, (378747/1000000)⟩⟩, ⟨.polynomial 20, [5, 9, 45], ⟨125, true, (326527/1000000)⟩⟩, ⟨.polynomial 23, [17], ⟨134, false, (670379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [42, 61, 68, 70, 69, 14], ⟨356, true, (17649/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,1, false⟩, [43, 62, 69, 71, 30, 5], ⟨136, true, (63519/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [44, 63, 70, 72, 24, 5], ⟨367, true, (27631/200000)⟩⟩]
def state19 : List Endpoint := [⟨367, true, (27631/200000)⟩, ⟨136, true, (63519/500000)⟩, ⟨356, true, (17649/125000)⟩, ⟨134, false, (670379/1000000)⟩, ⟨125, true, (326527/1000000)⟩, ⟨239, true, (378747/1000000)⟩, ⟨237, true, (80963/250000)⟩, ⟨123, true, (78259/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [45, 64, 71, 73, 8, 5], ⟨369, true, (193551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [46, 65, 72, 74, 16, 63, 58], ⟨146, true, (79789/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [47, 66, 73, 75, 69, 16, 36], ⟨167, true, (108529/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [34, 49, 68, 27, 11, 2], ⟨379, true, (110619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [46, 5, 65, 68, 20, 62, 25], ⟨456, true, (21263/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, true⟩, [47, 6, 66, 69, 45, 43], ⟨156, false, (745833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 1,9, false⟩, [48, 7, 67, 70, 45, 43], ⟨169, false, (142687/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [43, 57, 58, 30, 69, 11], ⟨127, true, (60667/500000)⟩⟩]
def state20 : List Endpoint := [⟨127, true, (60667/500000)⟩, ⟨169, false, (142687/250000)⟩, ⟨156, false, (745833/1000000)⟩, ⟨456, true, (21263/125000)⟩, ⟨379, true, (110619/1000000)⟩, ⟨167, true, (108529/1000000)⟩, ⟨146, true, (79789/250000)⟩, ⟨369, true, (193551/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [43, 55, 17, 59, 35, 40, 16], ⟨37, true, (40179/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [44, 56, 18, 60, 21, 39, 31], ⟨67, true, (84037/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [3, 56, 57, 7, 64, 12, 23], ⟨357, true, (16987/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [4, 57, 58, 8, 32, 6, 63], ⟨457, true, (144119/1000000)⟩⟩, ⟨.polynomial 27, [3, 77, 8], ⟨39, true, (525051/1000000)⟩⟩, ⟨.polynomial 28, [3, 78, 59], ⟨69, true, (177037/500000)⟩⟩, ⟨.polynomial 29, [78, 75, 15], ⟨123, true, (156519/500000)⟩⟩, ⟨.polynomial 46, [79, 75, 15], ⟨237, true, (64831/200000)⟩⟩]
def state21 : List Endpoint := [⟨237, true, (64831/200000)⟩, ⟨123, true, (156519/500000)⟩, ⟨69, true, (177037/500000)⟩, ⟨39, true, (525051/1000000)⟩, ⟨457, true, (144119/1000000)⟩, ⟨357, true, (16987/100000)⟩, ⟨67, true, (84037/500000)⟩, ⟨37, true, (40179/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 30, [80, 75, 15], ⟨239, true, (379551/1000000)⟩⟩, ⟨.polynomial 31, [27, 9, 67], ⟨125, true, (326641/1000000)⟩⟩, ⟨.polynomial 32, [6, 69, 68], ⟨145, true, (330119/1000000)⟩⟩, ⟨.polynomial 3, [51, 83, 90, 4, 64], ⟨136, true, (127039/1000000)⟩⟩, ⟨.polynomial 47, [91, 4, 11, 84, 65], ⟨367, true, (138529/1000000)⟩⟩, ⟨.polynomial 36, [92, 4, 8, 85, 66], ⟨369, true, (48527/250000)⟩⟩, ⟨.polynomial 37, [55, 76, 7, 80, 25], ⟨235, true, (234307/1000000)⟩⟩, ⟨.polynomial 38, [56, 4, 85, 81, 26], ⟨245, true, (215581/1000000)⟩⟩]
def state22 : List Endpoint := [⟨245, true, (215581/1000000)⟩, ⟨235, true, (234307/1000000)⟩, ⟨369, true, (48527/250000)⟩, ⟨367, true, (138529/1000000)⟩, ⟨136, true, (127039/1000000)⟩, ⟨145, true, (330119/1000000)⟩, ⟨125, true, (326641/1000000)⟩, ⟨239, true, (379551/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨245, true, (215581/1000000)⟩, ⟨235, true, (234307/1000000)⟩, ⟨369, true, (48527/250000)⟩, ⟨367, true, (138529/1000000)⟩, ⟨136, true, (127039/1000000)⟩, ⟨145, true, (330119/1000000)⟩, ⟨125, true, (326641/1000000)⟩, ⟨123, true, (156519/500000)⟩, ⟨69, true, (177037/500000)⟩, ⟨39, true, (525051/1000000)⟩, ⟨457, true, (144119/1000000)⟩, ⟨357, true, (16987/100000)⟩, ⟨67, true, (84037/500000)⟩, ⟨37, true, (40179/125000)⟩, ⟨169, false, (142687/250000)⟩, ⟨156, false, (745833/1000000)⟩, ⟨456, true, (21263/125000)⟩, ⟨146, true, (79789/250000)⟩, ⟨249, true, (245389/1000000)⟩, ⟨13, false, (62999/100000)⟩, ⟨34, true, (148679/500000)⟩, ⟨24, true, (21873/100000)⟩, ⟨259, true, (154561/1000000)⟩, ⟨16, true, (15081/125000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 35, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 6, [25, 5, 60, 47, 30], ⟨14, true, (240179/1000000)⟩⟩, ⟨.polynomial 7, [53, 41, 7, 42, 30], ⟨127, true, (15169/125000)⟩⟩, ⟨.polynomial 40, [11, 44, 60, 47, 35], ⟨359, true, (57819/500000)⟩⟩, ⟨.polynomial 41, [12, 39, 58, 5, 27], ⟨379, true, (55491/500000)⟩⟩, ⟨.polynomial 42, [30, 12, 49, 67, 22, 65, 35], ⟨46, true, (3657/20000)⟩⟩, ⟨.polynomial 48, [2, 26, 63, 31, 14, 5, 39], ⟨249, true, (246807/1000000)⟩⟩, ⟨.polynomial 15, [71, 46, 13, 65, 70, 17, 25], ⟨257, true, (112473/1000000)⟩⟩, ⟨.polynomial 43, [12, 43, 24, 45, 23, 44, 22], ⟨479, true, (10217/100000)⟩⟩]
def state23 : List Endpoint := [⟨479, true, (10217/100000)⟩, ⟨257, true, (112473/1000000)⟩, ⟨249, true, (246807/1000000)⟩, ⟨46, true, (3657/20000)⟩, ⟨379, true, (55491/500000)⟩, ⟨359, true, (57819/500000)⟩, ⟨127, true, (15169/125000)⟩, ⟨14, true, (240179/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 16, [21, 63, 4], ⟨39, true, (262707/500000)⟩⟩, ⟨.polynomial 18, [63, 60, 13], ⟨123, true, (313039/1000000)⟩⟩, ⟨.polynomial 49, [64, 60, 13], ⟨237, true, (324529/1000000)⟩⟩, ⟨.polynomial 19, [65, 60, 13], ⟨239, true, (95027/250000)⟩⟩, ⟨.polynomial 20, [5, 10, 52], ⟨125, true, (13073/40000)⟩⟩, ⟨.polynomial 23, [18], ⟨134, false, (669881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,5, false⟩, [49, 68, 75, 77, 76, 15], ⟨356, true, (35337/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [50, 69, 76, 78, 28, 4], ⟨367, true, (138609/1000000)⟩⟩]
def state24 : List Endpoint := [⟨367, true, (138609/1000000)⟩, ⟨356, true, (35337/250000)⟩, ⟨134, false, (669881/1000000)⟩, ⟨125, true, (13073/40000)⟩, ⟨239, true, (95027/250000)⟩, ⟨237, true, (324529/1000000)⟩, ⟨123, true, (313039/1000000)⟩, ⟨39, true, (262707/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [51, 70, 77, 79, 7, 4], ⟨369, true, (97153/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [52, 71, 78, 80, 16, 69, 64], ⟨146, true, (159623/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [53, 72, 79, 81, 75, 16, 45], ⟨167, true, (108557/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [43, 55, 74, 31, 10, 2], ⟨379, true, (111069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [52, 24, 71, 74, 20, 68, 25], ⟨456, true, (170343/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [50, 61, 62, 31, 73, 8], ⟨127, true, (60691/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [50, 59, 14, 63, 42, 47, 13], ⟨37, true, (16089/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [51, 60, 15, 64, 18, 46, 31], ⟨67, true, (84207/500000)⟩⟩]
def state25 : List Endpoint := [⟨67, true, (84207/500000)⟩, ⟨37, true, (16089/50000)⟩, ⟨127, true, (60691/500000)⟩, ⟨456, true, (170343/1000000)⟩, ⟨379, true, (111069/1000000)⟩, ⟨167, true, (108557/1000000)⟩, ⟨146, true, (159623/500000)⟩, ⟨369, true, (97153/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,5, false⟩, [38, 60, 61, 5, 68, 9, 21], ⟨357, true, (170141/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [39, 61, 62, 6, 30, 4, 67], ⟨457, true, (144239/1000000)⟩⟩, ⟨.polynomial 27, [3, 81, 6], ⟨39, true, (525849/1000000)⟩⟩, ⟨.polynomial 28, [3, 82, 63], ⟨69, true, (177207/500000)⟩⟩, ⟨.polynomial 46, [82, 78, 12], ⟨237, true, (324609/1000000)⟩⟩, ⟨.polynomial 30, [83, 78, 12], ⟨239, true, (190153/500000)⟩⟩, ⟨.polynomial 31, [23, 8, 70], ⟨125, true, (65371/200000)⟩⟩, ⟨.polynomial 32, [5, 72, 71], ⟨145, true, (330239/1000000)⟩⟩]
def state26 : List Endpoint := [⟨145, true, (330239/1000000)⟩, ⟨125, true, (65371/200000)⟩, ⟨239, true, (190153/500000)⟩, ⟨237, true, (324609/1000000)⟩, ⟨69, true, (177207/500000)⟩, ⟨39, true, (525849/1000000)⟩, ⟨457, true, (144239/1000000)⟩, ⟨357, true, (170141/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨145, true, (330239/1000000)⟩, ⟨125, true, (65371/200000)⟩, ⟨239, true, (190153/500000)⟩, ⟨237, true, (324609/1000000)⟩, ⟨69, true, (177207/500000)⟩, ⟨39, true, (525849/1000000)⟩, ⟨457, true, (144239/1000000)⟩, ⟨357, true, (170141/1000000)⟩, ⟨67, true, (84207/500000)⟩, ⟨37, true, (16089/50000)⟩, ⟨456, true, (170343/1000000)⟩, ⟨146, true, (159623/500000)⟩, ⟨134, false, (669881/1000000)⟩, ⟨123, true, (313039/1000000)⟩, ⟨249, true, (246807/1000000)⟩, ⟨136, true, (127039/1000000)⟩, ⟨169, false, (142687/250000)⟩, ⟨156, false, (745833/1000000)⟩, ⟨13, false, (62999/100000)⟩, ⟨34, true, (148679/500000)⟩, ⟨24, true, (21873/100000)⟩, ⟨259, true, (154561/1000000)⟩, ⟨16, true, (15081/125000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 18, 22, 26, 36, 46, 47, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [59, 3, 9, 52, 34], ⟨367, true, (138701/1000000)⟩⟩, ⟨.polynomial 36, [60, 3, 6, 53, 35], ⟨369, true, (97221/500000)⟩⟩, ⟨.polynomial 38, [27, 2, 52, 48, 14], ⟨245, true, (215791/1000000)⟩⟩, ⟨.polynomial 6, [27, 3, 61, 48, 32], ⟨14, true, (240217/1000000)⟩⟩, ⟨.polynomial 7, [54, 43, 5, 44, 32], ⟨127, true, (121387/1000000)⟩⟩, ⟨.polynomial 40, [10, 46, 61, 48, 37], ⟨359, true, (115727/1000000)⟩⟩, ⟨.polynomial 41, [11, 41, 59, 4, 29], ⟨379, true, (111157/1000000)⟩⟩, ⟨.polynomial 42, [32, 11, 50, 68, 21, 66, 37], ⟨46, true, (183151/1000000)⟩⟩]
def state27 : List Endpoint := [⟨46, true, (183151/1000000)⟩, ⟨379, true, (111157/1000000)⟩, ⟨359, true, (115727/1000000)⟩, ⟨127, true, (121387/1000000)⟩, ⟨14, true, (240217/1000000)⟩, ⟨245, true, (215791/1000000)⟩, ⟨369, true, (97221/500000)⟩, ⟨367, true, (138701/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 48, [2, 28, 64, 33, 13, 5, 41], ⟨249, true, (15447/62500)⟩⟩, ⟨.polynomial 15, [72, 48, 22, 66, 71, 16, 27], ⟨257, true, (56257/500000)⟩⟩, ⟨.polynomial 43, [10, 45, 21, 47, 20, 46, 27], ⟨479, true, (51113/500000)⟩⟩, ⟨.polynomial 16, [20, 64, 4], ⟨39, true, (525937/1000000)⟩⟩, ⟨.polynomial 49, [64, 60, 11], ⟨237, true, (324701/1000000)⟩⟩, ⟨.polynomial 19, [65, 60, 11], ⟨239, true, (190221/500000)⟩⟩, ⟨.polynomial 20, [4, 9, 53], ⟨125, true, (326901/1000000)⟩⟩, ⟨.polynomial 23, [15], ⟨134, false, (669761/1000000)⟩⟩]
def state28 : List Endpoint := [⟨134, false, (669761/1000000)⟩, ⟨125, true, (326901/1000000)⟩, ⟨239, true, (190221/500000)⟩, ⟨237, true, (324701/1000000)⟩, ⟨39, true, (525937/1000000)⟩, ⟨479, true, (51113/500000)⟩, ⟨257, true, (56257/500000)⟩, ⟨249, true, (15447/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [50, 68, 75, 77, 25, 3], ⟨367, true, (138721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [51, 69, 76, 78, 5, 3], ⟨369, true, (19449/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [52, 70, 77, 79, 14, 68, 63], ⟨146, true, (79817/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [53, 71, 78, 80, 74, 14, 45], ⟨167, true, (21713/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [43, 55, 73, 28, 8, 2], ⟨379, true, (55589/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [52, 36, 70, 73, 18, 67, 21], ⟨456, true, (213/1250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [50, 61, 62, 28, 72, 7], ⟨127, true, (60697/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [50, 59, 12, 63, 42, 47, 11], ⟨37, true, (64373/200000)⟩⟩]
def state29 : List Endpoint := [⟨37, true, (64373/200000)⟩, ⟨127, true, (60697/500000)⟩, ⟨456, true, (213/1250)⟩, ⟨379, true, (55589/500000)⟩, ⟨167, true, (21713/200000)⟩, ⟨146, true, (79817/250000)⟩, ⟨369, true, (19449/100000)⟩, ⟨367, true, (138721/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [51, 60, 13, 64, 16, 46, 28], ⟨67, true, (168517/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [41, 60, 61, 5, 25, 3, 66], ⟨457, true, (36067/250000)⟩⟩, ⟨.polynomial 27, [2, 79, 5], ⟨39, true, (526043/1000000)⟩⟩, ⟨.polynomial 28, [2, 80, 62], ⟨69, true, (354517/1000000)⟩⟩, ⟨.polynomial 46, [80, 76, 11], ⟨237, true, (324721/1000000)⟩⟩, ⟨.polynomial 30, [81, 76, 11], ⟨239, true, (38049/100000)⟩⟩, ⟨.polynomial 31, [20, 7, 69], ⟨125, true, (81727/250000)⟩⟩, ⟨.polynomial 32, [5, 71, 70], ⟨145, true, (82567/250000)⟩⟩]
def state30 : List Endpoint := [⟨145, true, (82567/250000)⟩, ⟨125, true, (81727/250000)⟩, ⟨239, true, (38049/100000)⟩, ⟨237, true, (324721/1000000)⟩, ⟨69, true, (354517/1000000)⟩, ⟨39, true, (526043/1000000)⟩, ⟨457, true, (36067/250000)⟩, ⟨67, true, (168517/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨145, true, (82567/250000)⟩, ⟨125, true, (81727/250000)⟩, ⟨239, true, (38049/100000)⟩, ⟨237, true, (324721/1000000)⟩, ⟨69, true, (354517/1000000)⟩, ⟨39, true, (526043/1000000)⟩, ⟨67, true, (168517/1000000)⟩, ⟨37, true, (64373/200000)⟩, ⟨456, true, (213/1250)⟩, ⟨146, true, (79817/250000)⟩, ⟨134, false, (669761/1000000)⟩, ⟨249, true, (15447/62500)⟩, ⟨136, true, (127039/1000000)⟩, ⟨169, false, (142687/250000)⟩, ⟨156, false, (745833/1000000)⟩, ⟨34, true, (148679/500000)⟩, ⟨24, true, (21873/100000)⟩, ⟨259, true, (154561/1000000)⟩, ⟨16, true, (15081/125000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 7, 8, 10, 13, 16, 23, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 47, [55, 3, 7, 48, 30], ⟨367, true, (138743/1000000)⟩⟩, ⟨.polynomial 36, [56, 3, 6, 49, 31], ⟨369, true, (194523/1000000)⟩⟩, ⟨.polynomial 38, [23, 2, 48, 44, 12], ⟨245, true, (107921/500000)⟩⟩, ⟨.polynomial 6, [23, 3, 57, 44, 28], ⟨14, true, (120113/500000)⟩⟩, ⟨.polynomial 7, [50, 39, 5, 40, 28], ⟨127, true, (30349/250000)⟩⟩, ⟨.polynomial 40, [10, 42, 57, 44, 33], ⟨359, true, (28937/250000)⟩⟩, ⟨.polynomial 41, [11, 37, 55, 4, 25], ⟨379, true, (111199/1000000)⟩⟩, ⟨.polynomial 42, [28, 11, 46, 64, 18, 62, 33], ⟨46, true, (2863/15625)⟩⟩]
def state31 : List Endpoint := [⟨46, true, (2863/15625)⟩, ⟨379, true, (111199/1000000)⟩, ⟨359, true, (28937/250000)⟩, ⟨127, true, (30349/250000)⟩, ⟨14, true, (120113/500000)⟩, ⟨245, true, (107921/500000)⟩, ⟨369, true, (194523/1000000)⟩, ⟨367, true, (138743/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 48, [2, 24, 60, 29, 13, 5, 37], ⟨249, true, (49447/200000)⟩⟩, ⟨.polynomial 43, [9, 40, 18, 42, 17, 41, 23], ⟨479, true, (639/6250)⟩⟩, ⟨.polynomial 16, [17, 59, 3], ⟨39, true, (32879/62500)⟩⟩, ⟨.polynomial 49, [59, 55, 10], ⟨237, true, (324743/1000000)⟩⟩, ⟨.polynomial 19, [60, 55, 10], ⟨239, true, (380523/1000000)⟩⟩, ⟨.polynomial 23, [13], ⟨134, false, (167433/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [44, 62, 69, 71, 21, 2], ⟨367, true, (34687/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [45, 63, 70, 72, 4, 2], ⟨369, true, (97267/500000)⟩⟩]
def state32 : List Endpoint := [⟨369, true, (97267/500000)⟩, ⟨367, true, (34687/250000)⟩, ⟨134, false, (167433/250000)⟩, ⟨239, true, (380523/1000000)⟩, ⟨237, true, (324743/1000000)⟩, ⟨39, true, (32879/62500)⟩, ⟨479, true, (639/6250)⟩, ⟨249, true, (49447/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [46, 64, 71, 73, 12, 62, 57], ⟨146, true, (319273/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [47, 65, 72, 74, 68, 12, 39], ⟨167, true, (108567/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [37, 49, 67, 24, 7, 2], ⟨379, true, (27801/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [46, 31, 64, 67, 16, 61, 19], ⟨456, true, (85207/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [43, 52, 10, 56, 35, 40, 9], ⟨37, true, (64377/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [44, 53, 11, 57, 13, 39, 25], ⟨67, true, (168547/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [35, 53, 54, 4, 22, 2, 59], ⟨457, true, (5771/40000)⟩⟩, ⟨.polynomial 27, [2, 72, 4], ⟨39, true, (526089/1000000)⟩⟩]
def state33 : List Endpoint := [⟨39, true, (526089/1000000)⟩, ⟨457, true, (5771/40000)⟩, ⟨67, true, (168547/1000000)⟩, ⟨37, true, (64377/200000)⟩, ⟨456, true, (85207/500000)⟩, ⟨379, true, (27801/250000)⟩, ⟨167, true, (108567/1000000)⟩, ⟨146, true, (319273/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 28, [2, 73, 55], ⟨69, true, (354547/1000000)⟩⟩, ⟨.polynomial 46, [73, 69, 10], ⟨237, true, (81187/250000)⟩⟩, ⟨.polynomial 30, [74, 69, 10], ⟨239, true, (190267/500000)⟩⟩, ⟨.polynomial 32, [4, 63, 62], ⟨145, true, (13211/40000)⟩⟩, ⟨.polynomial 50, [10, 60, 59], ⟨169, true, (294567/1000000)⟩⟩, ⟨.polynomial 47, [84, 3, 8, 77, 59], ⟨367, true, (69377/500000)⟩⟩, ⟨.polynomial 36, [85, 3, 6, 78, 60], ⟨369, true, (97271/500000)⟩⟩, ⟨.polynomial 38, [52, 3, 77, 73, 17], ⟨245, true, (107927/500000)⟩⟩]
def state34 : List Endpoint := [⟨245, true, (107927/500000)⟩, ⟨369, true, (97271/500000)⟩, ⟨367, true, (69377/500000)⟩, ⟨169, true, (294567/1000000)⟩, ⟨145, true, (13211/40000)⟩, ⟨239, true, (190267/500000)⟩, ⟨237, true, (81187/250000)⟩, ⟨69, true, (354547/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨245, true, (107927/500000)⟩, ⟨369, true, (97271/500000)⟩, ⟨367, true, (69377/500000)⟩, ⟨169, true, (294567/1000000)⟩, ⟨145, true, (13211/40000)⟩, ⟨69, true, (354547/1000000)⟩, ⟨39, true, (526089/1000000)⟩, ⟨67, true, (168547/1000000)⟩, ⟨37, true, (64377/200000)⟩, ⟨456, true, (85207/500000)⟩, ⟨167, true, (108567/1000000)⟩, ⟨146, true, (319273/1000000)⟩, ⟨249, true, (49447/200000)⟩, ⟨136, true, (127039/1000000)⟩, ⟨169, false, (142687/250000)⟩, ⟨156, false, (745833/1000000)⟩, ⟨34, true, (148679/500000)⟩, ⟨24, true, (21873/100000)⟩, ⟨259, true, (154561/1000000)⟩, ⟨16, true, (15081/125000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 14, 15, 23, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 6, [21, 4, 53, 40, 24], ⟨14, true, (240229/1000000)⟩⟩, ⟨.polynomial 40, [7, 37, 52, 39, 28], ⟨359, true, (115753/1000000)⟩⟩, ⟨.polynomial 41, [8, 32, 50, 3, 22], ⟨379, true, (111209/1000000)⟩⟩, ⟨.polynomial 42, [25, 8, 41, 59, 15, 57, 28], ⟨46, true, (183253/1000000)⟩⟩, ⟨.polynomial 48, [2, 21, 55, 26, 10, 4, 32], ⟨249, true, (49451/200000)⟩⟩, ⟨.polynomial 43, [9, 35, 16, 37, 14, 36, 20], ⟨479, true, (102243/1000000)⟩⟩, ⟨.polynomial 16, [14, 54, 3], ⟨39, true, (263047/500000)⟩⟩, ⟨.polynomial 49, [54, 50, 9], ⟨237, true, (162377/500000)⟩⟩]
def state35 : List Endpoint := [⟨237, true, (162377/500000)⟩, ⟨39, true, (263047/500000)⟩, ⟨479, true, (102243/1000000)⟩, ⟨249, true, (49451/200000)⟩, ⟨46, true, (183253/1000000)⟩, ⟨379, true, (111209/1000000)⟩, ⟨359, true, (115753/1000000)⟩, ⟨14, true, (240229/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 19, [55, 50, 9], ⟨239, true, (190271/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,7, false⟩, [38, 56, 63, 65, 17, 1], ⟨367, true, (27751/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [39, 57, 64, 66, 3, 1], ⟨369, true, (38909/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [40, 58, 65, 67, 10, 56, 51], ⟨146, true, (12771/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [32, 42, 60, 19, 5, 1], ⟨379, true, (111211/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [39, 26, 57, 60, 13, 54, 17], ⟨456, true, (170417/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [37, 45, 8, 49, 30, 35, 7], ⟨37, true, (32189/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [38, 46, 9, 50, 11, 34, 20], ⟨67, true, (33711/200000)⟩⟩]
def state36 : List Endpoint := [⟨67, true, (33711/200000)⟩, ⟨37, true, (32189/100000)⟩, ⟨456, true, (170417/1000000)⟩, ⟨379, true, (111211/1000000)⟩, ⟨146, true, (12771/40000)⟩, ⟨369, true, (38909/200000)⟩, ⟨367, true, (27751/200000)⟩, ⟨239, true, (190271/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [30, 46, 47, 26, 20, 2, 52], ⟨457, true, (144277/1000000)⟩⟩, ⟨.polynomial 27, [2, 65, 4], ⟨39, true, (526101/1000000)⟩⟩, ⟨.polynomial 28, [2, 66, 48], ⟨69, true, (70911/200000)⟩⟩, ⟨.polynomial 46, [66, 62, 9], ⟨237, true, (64951/200000)⟩⟩, ⟨.polynomial 30, [67, 62, 9], ⟨239, true, (76109/200000)⟩⟩, ⟨.polynomial 32, [4, 56, 55], ⟨145, true, (330277/1000000)⟩⟩, ⟨.polynomial 47, [76, 2, 7, 69, 51], ⟨367, true, (34689/250000)⟩⟩, ⟨.polynomial 36, [77, 2, 5, 70, 52], ⟨369, true, (194547/1000000)⟩⟩]
def state37 : List Endpoint := [⟨369, true, (194547/1000000)⟩, ⟨367, true, (34689/250000)⟩, ⟨145, true, (330277/1000000)⟩, ⟨239, true, (76109/200000)⟩, ⟨237, true, (64951/200000)⟩, ⟨69, true, (70911/200000)⟩, ⟨39, true, (526101/1000000)⟩, ⟨457, true, (144277/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨369, true, (194547/1000000)⟩, ⟨367, true, (34689/250000)⟩, ⟨145, true, (330277/1000000)⟩, ⟨69, true, (70911/200000)⟩, ⟨39, true, (526101/1000000)⟩, ⟨457, true, (144277/1000000)⟩, ⟨37, true, (32189/100000)⟩, ⟨456, true, (170417/1000000)⟩, ⟨146, true, (12771/40000)⟩, ⟨249, true, (49451/200000)⟩, ⟨169, true, (294567/1000000)⟩, ⟨136, true, (127039/1000000)⟩, ⟨156, false, (745833/1000000)⟩, ⟨34, true, (148679/500000)⟩, ⟨259, true, (154561/1000000)⟩, ⟨16, true, (15081/125000)⟩, ⟨69, false, (602633/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 5, 6, 7, 9, 10, 12, 19, 27, 37, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [46, 2, 44, 35, 20], ⟨45, true, (199241/1000000)⟩⟩, ⟨.polynomial 40, [5, 31, 43, 33, 23], ⟨359, true, (23151/200000)⟩⟩, ⟨.polynomial 41, [6, 27, 41, 2, 18], ⟨379, true, (27803/250000)⟩⟩, ⟨.polynomial 42, [21, 6, 35, 50, 12, 48, 24], ⟨46, true, (183259/1000000)⟩⟩, ⟨.polynomial 52, [39, 45, 6, 10, 38, 47, 24], ⟨47, true, (17943/100000)⟩⟩, ⟨.polynomial 43, [7, 30, 13, 32, 12, 31, 17], ⟨479, true, (25561/250000)⟩⟩, ⟨.polynomial 16, [12, 45, 3], ⟨39, true, (263051/500000)⟩⟩, ⟨.polynomial 53, [2, 46, 1], ⟨49, true, (187337/500000)⟩⟩]
def state38 : List Endpoint := [⟨49, true, (187337/500000)⟩, ⟨39, true, (263051/500000)⟩, ⟨479, true, (25561/250000)⟩, ⟨47, true, (17943/100000)⟩, ⟨46, true, (183259/1000000)⟩, ⟨379, true, (27803/250000)⟩, ⟨359, true, (23151/200000)⟩, ⟨45, true, (199241/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 49, [46, 44, 9], ⟨237, true, (81189/250000)⟩⟩, ⟨.polynomial 45, [38, 3, 35], ⟨149, true, (72061/250000)⟩⟩, ⟨.polynomial 23, [12], ⟨134, false, (669723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,9, false⟩, [35, 49, 56, 58, 53, 25, 9], ⟨569, true, (15911/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [31, 38, 6, 41, 25, 29, 5], ⟨37, true, (321891/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [32, 39, 7, 42, 9, 28, 16], ⟨67, true, (84279/500000)⟩⟩, ⟨.polynomial 27, [1, 53, 11], ⟨39, true, (526103/1000000)⟩⟩, ⟨.polynomial 28, [1, 54, 40], ⟨69, true, (177279/500000)⟩⟩]
def state39 : List Endpoint := [⟨69, true, (177279/500000)⟩, ⟨39, true, (526103/1000000)⟩, ⟨67, true, (84279/500000)⟩, ⟨37, true, (321891/1000000)⟩, ⟨569, true, (15911/100000)⟩, ⟨134, false, (669723/1000000)⟩, ⟨149, true, (72061/250000)⟩, ⟨237, true, (81189/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 47, [61, 7, 3, 54, 40], ⟨367, true, (138757/1000000)⟩⟩, ⟨.polynomial 49, [55, 53, 0], ⟨237, true, (324757/1000000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (324757/1000000)⟩, ⟨367, true, (138757/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-526103/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-187337/500000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-279/1000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((669723/1000000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-72061/250000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-15911/100000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-294567/1000000),[])]
def factor15 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-15081/125000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-127039/1000000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-324757/1000000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((855723/1000000),[]), (1,[3, 8])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-27803/250000),[])]
def factor22 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-177279/500000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor36 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor37 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation38
def factor38 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (0,2,3,9) [6, 7] false
end CoordinateRelation39
def factor39 : Polynomial := [(-1,[0, 1]), (1,[2, 13]), (1,[0, 12]), ((-93/125),[])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation40
def factor40 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation41
def factor41 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation42
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (111534721/100000000)
end CoordinateRelation42
def factor42 : Polynomial := [((220/251),[2, 11]), ((5995214971/25100000000),[0, 2]), ((-5995214971/25100000000),[0, 10]), ((-111534721/100000000),[4, 11]), ((111534721/100000000),[10]), ((-111534721/100000000),[2])]
namespace CoordinateRelation43
def terms : SignedPoly := earSupportTerms (5,1,0,6,3) true (8708401/6250000)
end CoordinateRelation43
def factor43 : Polynomial := [((-810808651/1568750000),[4, 7]), ((-220/251),[2, 7]), ((810808651/1568750000),[6]), ((-810808651/1568750000),[2]), ((8708401/6250000),[2, 5]), ((-8708401/6250000),[5, 6])]
namespace CoordinateRelation44
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (8767521/6250000)
end CoordinateRelation44
def factor44 : Polynomial := [((220/251),[2, 11]), ((-825647771/1568750000),[5, 10]), ((825647771/1568750000),[2, 5]), ((-8767521/6250000),[4, 11]), ((8767521/6250000),[10]), ((-8767521/6250000),[2])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨39, true, (526103/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((526103/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (187337/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((187337/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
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
  · have he := hb (⟨134, false, (669723/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((669723/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (72061/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((72061/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (15911/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((15911/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (294567/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((294567/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (15081/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((15081/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (127039/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((127039/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (324757/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((324757/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (144277/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((144277/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (27803/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((27803/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (177279/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((177279/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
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
  · have he := p.projected_budgets.2.t7
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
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
  · have hr := quad_cost_clause p.domain hs (0,2,3,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation40.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation40.rel.index facts true).getD [] = (CoordinateRelation40.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.rel.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation41.terms (by simpa [CoordinateRelation41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (4463/10000) (111534721/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (4463/10000) (199241/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (199241/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.terms) hs (by decide +kernel) hr
    have hU := hb (⟨35, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor42
    norm_num [CoordinateRelation42.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 5 1 0 6 3 true (2641/5000) (3473/10000) (3049/10000) (8708401/6250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,1,0) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨15, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (1,0,6) true (3473/10000) (15081/125000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨16, true, (15081/125000)⟩) (by decide +kernel)))
      (square_floor hs (0,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨36, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,5,6)) :=
      Bracket.read_sound (b := (3,5,6)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,5,6)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor43
    norm_num [CoordinateRelation43.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (2873/5000) (8767521/6250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (2873/5000) (330277/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨145, true, (330277/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation44.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor44
    norm_num [CoordinateRelation44.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]

def terminalBox : Box := [((370523/1000000),(52781/125000)), ((191947/1000000),(48971/125000)), ((94687/125000),(825313/1000000)), ((92073/200000),(333493/500000)), ((94687/125000),(825313/1000000)), ((172209/250000),(85503/100000)), ((193559/500000),(248577/500000)), ((134607/1000000),(53021/200000)), ((14699/62500),(84597/200000)), ((669991/1000000),(865741/1000000)), ((809083/1000000),1), ((134607/1000000),(429601/1000000)), ((191947/1000000),(433269/1000000)), ((37931/40000),1)]

def box0 : Box := [((370523/1000000),(558181/1000000)), ((45951/250000),(48971/125000)), ((76029/125000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((172209/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((727441/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(370523/1000000)⟩, ⟨0,1,false,(48971/125000)⟩, ⟨0,2,true,(76029/125000)⟩, ⟨1,1,true,(45951/250000)⟩, ⟨1,5,true,(151977/250000)⟩, ⟨2,13,true,(727441/1000000)⟩, ⟨3,0,false,(558181/1000000)⟩, ⟨3,5,true,(172209/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((370523/1000000),(558181/1000000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(220/251)), ((566731/1000000),(220/251)), ((172209/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((387173/500000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(433269/1000000)), ((155507/200000),1)]
def cutGroup1 : List Cut := [⟨4,13,true,(751853/1000000)⟩, ⟨5,4,true,(566731/1000000)⟩, ⟨5,12,false,(433269/1000000)⟩, ⟨5,13,true,(155507/200000)⟩, ⟨6,12,true,(45951/250000)⟩, ⟨7,11,true,(134259/1000000)⟩, ⟨8,2,false,(874703/1000000)⟩, ⟨8,10,true,(387173/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((370523/1000000),(558181/1000000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(333493/500000)), ((566731/1000000),(220/251)), ((172209/250000),(865741/1000000)), ((121813/500000),(591963/1000000)), ((134607/1000000),(159611/250000)), ((31/251),(220/251)), ((31/251),(220/251)), ((387173/500000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(433269/1000000)), ((172503/200000),1)]
def cutGroup2 : List Cut := [⟨9,3,false,(333493/500000)⟩, ⟨10,13,true,(172503/200000)⟩, ⟨11,5,false,(865741/1000000)⟩, ⟨12,7,true,(134607/1000000)⟩, ⟨13,7,false,(385151/500000)⟩, ⟨14,7,false,(159611/250000)⟩, ⟨15,6,true,(121813/500000)⟩, ⟨16,6,false,(591963/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((370523/1000000),(558181/1000000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(333493/500000)), ((566731/1000000),(220/251)), ((172209/250000),(865741/1000000)), ((291847/1000000),(591963/1000000)), ((134607/1000000),(767/1600)), ((46949/250000),(84597/200000)), ((470049/1000000),(865741/1000000)), ((387173/500000),1), ((134259/1000000),(31657/55000)), ((45951/250000),(433269/1000000)), ((172503/200000),1)]
def cutGroup3 : List Cut := [⟨16,7,false,(767/1600)⟩, ⟨17,9,true,(470049/1000000)⟩, ⟨18,8,false,(41149/50000)⟩, ⟨19,9,false,(865741/1000000)⟩, ⟨20,8,true,(46949/250000)⟩, ⟨21,8,false,(138999/250000)⟩, ⟨22,6,true,(291847/1000000)⟩, ⟨23,8,false,(84597/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((370523/1000000),(558181/1000000)), ((45951/250000),(48971/125000)), ((76029/125000),(874703/1000000)), ((23343/55000),(333493/500000)), ((566731/1000000),(874703/1000000)), ((172209/250000),(865741/1000000)), ((193559/500000),(248577/500000)), ((134607/1000000),(265621/1000000)), ((14699/62500),(84597/200000)), ((669991/1000000),(865741/1000000)), ((387173/500000),1), ((134607/1000000),(31657/55000)), ((45951/250000),(433269/1000000)), ((878097/1000000),1)]
def cutGroup4 : List Cut := [⟨24,9,true,(669991/1000000)⟩, ⟨25,6,false,(248577/500000)⟩, ⟨25,7,false,(265621/1000000)⟩, ⟨26,8,true,(14699/62500)⟩, ⟨27,6,true,(193559/500000)⟩, ⟨27,13,true,(878097/1000000)⟩, ⟨28,4,false,(874703/1000000)⟩, ⟨29,11,true,(134607/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((370523/1000000),(558181/1000000)), ((191947/1000000),(48971/125000)), ((76029/125000),(825313/1000000)), ((92073/200000),(333493/500000)), ((566731/1000000),(825313/1000000)), ((172209/250000),(85503/100000)), ((193559/500000),(248577/500000)), ((134607/1000000),(265621/1000000)), ((14699/62500),(84597/200000)), ((669991/1000000),(865741/1000000)), ((387173/500000),1), ((134607/1000000),(429601/1000000)), ((191947/1000000),(433269/1000000)), ((878097/1000000),1)]
def cutGroup5 : List Cut := [⟨30,2,false,(825313/1000000)⟩, ⟨30,11,false,(429601/1000000)⟩, ⟨31,4,false,(825313/1000000)⟩, ⟨32,5,false,(85503/100000)⟩, ⟨33,12,true,(191947/1000000)⟩, ⟨34,1,true,(191947/1000000)⟩, ⟨35,3,true,(454523/1000000)⟩, ⟨36,3,true,(92073/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((370523/1000000),(52781/125000)), ((191947/1000000),(48971/125000)), ((94687/125000),(825313/1000000)), ((92073/200000),(333493/500000)), ((94687/125000),(825313/1000000)), ((172209/250000),(85503/100000)), ((193559/500000),(248577/500000)), ((134607/1000000),(265621/1000000)), ((14699/62500),(84597/200000)), ((669991/1000000),(865741/1000000)), ((387173/500000),1), ((134607/1000000),(429601/1000000)), ((191947/1000000),(433269/1000000)), ((37931/40000),1)]
def cutGroup6 : List Cut := [⟨37,0,false,(274631/500000)⟩, ⟨37,4,true,(295483/500000)⟩, ⟨38,2,true,(608307/1000000)⟩, ⟨39,2,true,(12229/20000)⟩, ⟨40,0,false,(52781/125000)⟩, ⟨40,4,true,(94687/125000)⟩, ⟨40,13,true,(37931/40000)⟩, ⟨41,2,true,(94687/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨42,10,true,(781213/1000000)⟩, ⟨43,7,false,(53021/200000)⟩, ⟨44,10,true,(809083/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor0.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor0 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : False := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hACP hAQS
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
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  exact coordinate_false p hs hstate40

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rmmpmp
