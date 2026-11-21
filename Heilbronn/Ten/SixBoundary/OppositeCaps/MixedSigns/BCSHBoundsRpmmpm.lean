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

/-! The scalar contradiction of the BC/SH route BoundsRpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmmpm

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

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (5,7,8) true, Bracket.fact (5,7,3) true, Bracket.fact (7,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩]) ht0 (by rfl)
  let tb13 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (5,7,3) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,5,8) false) :: (Bracket.fact (6,5,3) false) :: tb8
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht8 (by rfl)
  have hf13 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb14 := (Bracket.fact (2,9,6) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  exact ht14

def seeds : List Endpoint := [⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (-1,[679, 35]), (1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 44, 25], ⟨56, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [8, 45, 21], ⟨69, false, (65333/100000)⟩⟩, ⟨.polynomial 1, [9, 46, 37], ⟨369, false, (46733/100000)⟩⟩, ⟨.polynomial 2, [49, 40, 48, 42, 10], ⟨15, true, (107811/1000000)⟩⟩, ⟨.polynomial 3, [51, 28, 48, 33, 12], ⟨346, true, (99119/1000000)⟩⟩, ⟨.polynomial 4, [51, 29, 49, 31, 13], ⟨356, true, (157597/1000000)⟩⟩, ⟨.polynomial 5, [50, 28, 48, 30, 14], ⟨369, true, (68553/500000)⟩⟩, ⟨.polynomial 6, [53, 25, 46, 37, 13], ⟨359, true, (22037/200000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (22037/200000)⟩, ⟨369, true, (68553/500000)⟩, ⟨356, true, (157597/1000000)⟩, ⟨346, true, (99119/1000000)⟩, ⟨15, true, (107811/1000000)⟩, ⟨369, false, (46733/100000)⟩, ⟨69, false, (65333/100000)⟩, ⟨56, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [52, 21, 43, 32, 5], ⟨16, true, (111043/1000000)⟩⟩, ⟨.polynomial 8, [51, 25, 46, 1, 9], ⟨59, true, (10839/100000)⟩⟩, ⟨.polynomial 9, [31, 0, 21, 56, 3, 50, 9], ⟨379, true, (15817/125000)⟩⟩, ⟨.polynomial 10, [57, 22, 3, 47, 1, 32, 18], ⟨567, true, (20223/200000)⟩⟩, ⟨.polynomial 11, [58, 23, 52, 5, 55, 27, 10], ⟨357, true, (7901/50000)⟩⟩, ⟨.polynomial 12, [57, 54, 8], ⟨34, true, (285119/1000000)⟩⟩, ⟨.polynomial 13, [58, 5, 38], ⟨13, true, (297043/1000000)⟩⟩, ⟨.polynomial 14, [38, 4, 27], ⟨139, true, (39067/125000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (39067/125000)⟩, ⟨13, true, (297043/1000000)⟩, ⟨34, true, (285119/1000000)⟩, ⟨357, true, (7901/50000)⟩, ⟨567, true, (20223/200000)⟩, ⟨379, true, (15817/125000)⟩, ⟨59, true, (10839/100000)⟩, ⟨16, true, (111043/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [25, 3, 56, 59, 58, 6], ⟨79, true, (54069/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [25, 41, 8, 61, 26, 13], ⟨56, false, (614287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,9, false⟩, [26, 42, 9, 62, 25, 55], ⟨69, false, (589683/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [27, 43, 10, 63, 5, 48], ⟨346, true, (99981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [28, 44, 11, 64, 62, 4], ⟨369, true, (17729/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [28, 10, 4, 64, 31, 24], ⟨237, false, (121559/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [4, 10, 58, 62, 59, 38, 35], ⟨179, true, (121159/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [4, 34, 6, 59, 9, 3, 50], ⟨347, true, (70337/500000)⟩⟩]
def state2 : List Endpoint := [⟨347, true, (70337/500000)⟩, ⟨179, true, (121159/1000000)⟩, ⟨237, false, (121559/200000)⟩, ⟨369, true, (17729/125000)⟩, ⟨346, true, (99981/1000000)⟩, ⟨69, false, (589683/1000000)⟩, ⟨56, false, (614287/1000000)⟩, ⟨79, true, (54069/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [5, 35, 7, 60, 70, 18, 16], ⟨357, true, (105477/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [6, 36, 8, 61, 67, 4], ⟨379, true, (135461/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [4, 47, 58, 60, 74, 11, 64], ⟨16, true, (124221/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, true⟩, [29, 44, 50, 3, 32, 31], ⟨237, false, (294981/500000)⟩⟩, ⟨.polynomial 15, [72, 1, 52], ⟨13, true, (310221/1000000)⟩⟩, ⟨.polynomial 16, [65, 12, 40], ⟨69, true, (147069/500000)⟩⟩, ⟨.polynomial 17, [53, 4, 7], ⟨139, true, (17481/50000)⟩⟩, ⟨.polynomial 18, [45, 8, 42], ⟨169, true, (307159/1000000)⟩⟩]
def state3 : List Endpoint := [⟨169, true, (307159/1000000)⟩, ⟨139, true, (17481/50000)⟩, ⟨69, true, (147069/500000)⟩, ⟨13, true, (310221/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨16, true, (124221/1000000)⟩, ⟨379, true, (135461/1000000)⟩, ⟨357, true, (105477/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨169, true, (307159/1000000)⟩, ⟨139, true, (17481/50000)⟩, ⟨69, true, (147069/500000)⟩, ⟨13, true, (310221/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨16, true, (124221/1000000)⟩, ⟨357, true, (105477/500000)⟩, ⟨179, true, (121159/1000000)⟩, ⟨69, false, (589683/1000000)⟩, ⟨56, false, (614287/1000000)⟩, ⟨79, true, (54069/500000)⟩, ⟨59, true, (10839/100000)⟩, ⟨356, true, (157597/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 9, 13, 14, 15, 22, 26, 32, 33, 38, 39, 40, 41, 43, 46, 48, 49, 50, 51, 53, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 72, 74, 76, 78, 80] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 5, [40, 1, 39, 27, 17], ⟨369, true, (147057/1000000)⟩⟩, ⟨.polynomial 6, [42, 24, 12, 32, 16], ⟨359, true, (5647/50000)⟩⟩, ⟨.polynomial 8, [41, 23, 38, 0, 15], ⟨59, true, (108761/1000000)⟩⟩, ⟨.polynomial 9, [28, 0, 22, 44, 2, 41, 12], ⟨379, true, (143797/1000000)⟩⟩, ⟨.polynomial 19, [23, 7, 14, 31, 6, 30, 17], ⟨67, true, (3001/31250)⟩⟩, ⟨.polynomial 10, [46, 24, 3, 0, 2, 30, 21], ⟨567, true, (10187/100000)⟩⟩, ⟨.polynomial 20, [46, 1, 31], ⟨37, true, (17627/62500)⟩⟩, ⟨.polynomial 21, [2, 17, 26], ⟨69, true, (29717/100000)⟩⟩]
def state4 : List Endpoint := [⟨69, true, (29717/100000)⟩, ⟨37, true, (17627/62500)⟩, ⟨567, true, (10187/100000)⟩, ⟨67, true, (3001/31250)⟩, ⟨379, true, (143797/1000000)⟩, ⟨59, true, (108761/1000000)⟩, ⟨359, true, (5647/50000)⟩, ⟨369, true, (147057/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 14, [34, 4, 15], ⟨139, true, (89489/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [27, 15, 47, 2, 48, 6], ⟨79, true, (13579/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [27, 37, 15, 50, 49, 1], ⟨369, true, (18529/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [27, 0, 3, 51, 29, 8], ⟨56, false, (61253/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 6, 7, 50, 48, 33, 12], ⟨179, true, (25103/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [21, 32, 3, 8, 54, 25, 11], ⟨357, true, (106403/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [18, 39, 47, 49, 56, 17, 51], ⟨16, true, (63621/500000)⟩⟩, ⟨.polynomial 15, [55, 0, 42], ⟨13, true, (156621/500000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (156621/500000)⟩, ⟨16, true, (63621/500000)⟩, ⟨357, true, (106403/500000)⟩, ⟨179, true, (25103/200000)⟩, ⟨56, false, (61253/100000)⟩, ⟨369, true, (18529/125000)⟩, ⟨79, true, (13579/125000)⟩, ⟨139, true, (89489/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 16, [11, 6, 35], ⟨69, true, (4651/15625)⟩⟩, ⟨.polynomial 17, [43, 13, 4], ⟨139, true, (45289/125000)⟩⟩, ⟨.polynomial 18, [38, 5, 37], ⟨169, true, (62303/200000)⟩⟩, ⟨.polynomial 5, [59, 1, 58, 46, 36], ⟨369, true, (74423/500000)⟩⟩, ⟨.polynomial 6, [61, 43, 17, 51, 35], ⟨359, true, (56503/500000)⟩⟩, ⟨.polynomial 8, [60, 42, 57, 0, 34], ⟨59, true, (10877/100000)⟩⟩, ⟨.polynomial 9, [47, 0, 41, 63, 2, 60, 10], ⟨379, true, (144483/1000000)⟩⟩, ⟨.polynomial 19, [42, 7, 13, 50, 6, 49, 36], ⟨67, true, (96981/1000000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (96981/1000000)⟩, ⟨379, true, (144483/1000000)⟩, ⟨59, true, (10877/100000)⟩, ⟨359, true, (56503/500000)⟩, ⟨369, true, (74423/500000)⟩, ⟨169, true, (62303/200000)⟩, ⟨139, true, (45289/125000)⟩, ⟨69, true, (4651/15625)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 10, [65, 43, 3, 0, 2, 49, 40], ⟨567, true, (51003/500000)⟩⟩, ⟨.polynomial 20, [65, 1, 50], ⟨37, true, (282981/1000000)⟩⟩, ⟨.polynomial 21, [2, 16, 45], ⟨69, true, (298613/1000000)⟩⟩, ⟨.polynomial 14, [53, 4, 14], ⟨139, true, (181499/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [46, 14, 66, 2, 67, 6], ⟨79, true, (108753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [46, 56, 14, 69, 68, 1], ⟨369, true, (74471/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [46, 0, 3, 70, 48, 8], ⟨56, false, (152947/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 6, 7, 69, 67, 52, 12], ⟨179, true, (126217/1000000)⟩⟩]
def state7 : List Endpoint := [⟨179, true, (126217/1000000)⟩, ⟨56, false, (152947/250000)⟩, ⟨369, true, (74471/500000)⟩, ⟨79, true, (108753/1000000)⟩, ⟨139, true, (181499/500000)⟩, ⟨69, true, (298613/1000000)⟩, ⟨37, true, (282981/1000000)⟩, ⟨567, true, (51003/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨179, true, (126217/1000000)⟩, ⟨56, false, (152947/250000)⟩, ⟨79, true, (108753/1000000)⟩, ⟨67, true, (96981/1000000)⟩, ⟨379, true, (144483/1000000)⟩, ⟨59, true, (10877/100000)⟩, ⟨359, true, (56503/500000)⟩, ⟨13, true, (156621/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨69, false, (589683/1000000)⟩, ⟨356, true, (157597/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 3, 8, 9, 10, 11, 16, 36, 40, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [9, 17, 2, 3, 39, 10, 6], ⟨357, true, (212859/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [9, 24, 32, 34, 41, 8, 36], ⟨16, true, (63859/500000)⟩⟩, ⟨.polynomial 15, [40, 0, 27], ⟨13, true, (156859/500000)⟩⟩, ⟨.polynomial 16, [6, 5, 20], ⟨69, true, (149367/500000)⟩⟩, ⟨.polynomial 17, [28, 8, 4], ⟨139, true, (3637/10000)⟩⟩, ⟨.polynomial 18, [23, 5, 22], ⟨169, true, (312217/1000000)⟩⟩, ⟨.polynomial 5, [44, 1, 43, 31, 21], ⟨369, true, (149041/1000000)⟩⟩, ⟨.polynomial 6, [46, 28, 12, 36, 20], ⟨359, true, (7063/62500)⟩⟩]
def state8 : List Endpoint := [⟨359, true, (7063/62500)⟩, ⟨369, true, (149041/1000000)⟩, ⟨169, true, (312217/1000000)⟩, ⟨139, true, (3637/10000)⟩, ⟨69, true, (149367/500000)⟩, ⟨13, true, (156859/500000)⟩, ⟨16, true, (63859/500000)⟩, ⟨357, true, (212859/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 9, [31, 13, 25, 47, 1, 44, 9], ⟨379, true, (9043/62500)⟩⟩, ⟨.polynomial 19, [26, 6, 11, 34, 5, 33, 20], ⟨67, true, (19441/200000)⟩⟩, ⟨.polynomial 10, [49, 27, 2, 0, 15, 33, 24], ⟨567, true, (25509/250000)⟩⟩, ⟨.polynomial 20, [49, 1, 34], ⟨37, true, (56641/200000)⟩⟩, ⟨.polynomial 21, [2, 14, 29], ⟨69, true, (149479/500000)⟩⟩, ⟨.polynomial 14, [37, 4, 13], ⟨139, true, (72781/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [30, 13, 50, 2, 51, 19], ⟨79, true, (108781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [30, 40, 13, 53, 52, 1], ⟨369, true, (14907/100000)⟩⟩]
def state9 : List Endpoint := [⟨369, true, (14907/100000)⟩, ⟨79, true, (108781/1000000)⟩, ⟨139, true, (72781/200000)⟩, ⟨69, true, (149479/500000)⟩, ⟨37, true, (56641/200000)⟩, ⟨567, true, (25509/250000)⟩, ⟨67, true, (19441/200000)⟩, ⟨379, true, (9043/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [30, 0, 3, 54, 32, 21], ⟨56, false, (305827/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 6, 7, 53, 51, 36, 11], ⟨179, true, (126331/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [27, 35, 3, 8, 57, 28, 10], ⟨357, true, (106431/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [27, 42, 50, 52, 59, 16, 54], ⟨16, true, (127793/1000000)⟩⟩, ⟨.polynomial 15, [58, 0, 45], ⟨13, true, (313793/1000000)⟩⟩, ⟨.polynomial 16, [11, 6, 38], ⟨69, true, (149493/500000)⟩⟩, ⟨.polynomial 17, [46, 13, 4], ⟨139, true, (364019/1000000)⟩⟩, ⟨.polynomial 18, [41, 5, 40], ⟨169, true, (312331/1000000)⟩⟩]
def state10 : List Endpoint := [⟨169, true, (312331/1000000)⟩, ⟨139, true, (364019/1000000)⟩, ⟨69, true, (149493/500000)⟩, ⟨13, true, (313793/1000000)⟩, ⟨16, true, (127793/1000000)⟩, ⟨357, true, (106431/500000)⟩, ⟨179, true, (126331/1000000)⟩, ⟨56, false, (305827/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [62, 1, 61, 49, 39], ⟨369, true, (74543/500000)⟩⟩, ⟨.polynomial 9, [48, 30, 42, 64, 0, 61, 8], ⟨379, true, (72363/500000)⟩⟩, ⟨.polynomial 19, [43, 5, 11, 51, 4, 50, 37], ⟨67, true, (97253/1000000)⟩⟩, ⟨.polynomial 10, [66, 44, 19, 0, 32, 50, 41], ⟨567, true, (102043/1000000)⟩⟩, ⟨.polynomial 20, [66, 1, 51], ⟨37, true, (283253/1000000)⟩⟩, ⟨.polynomial 21, [2, 14, 46], ⟨69, true, (149517/500000)⟩⟩, ⟨.polynomial 14, [54, 4, 12], ⟨139, true, (364057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [47, 12, 67, 2, 68, 36], ⟨79, true, (108787/1000000)⟩⟩]
def state11 : List Endpoint := [⟨79, true, (108787/1000000)⟩, ⟨139, true, (364057/1000000)⟩, ⟨69, true, (149517/500000)⟩, ⟨37, true, (283253/1000000)⟩, ⟨567, true, (102043/1000000)⟩, ⟨67, true, (97253/1000000)⟩, ⟨379, true, (72363/500000)⟩, ⟨369, true, (74543/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨79, true, (108787/1000000)⟩, ⟨139, true, (364057/1000000)⟩, ⟨69, true, (149517/500000)⟩, ⟨567, true, (102043/1000000)⟩, ⟨67, true, (97253/1000000)⟩, ⟨379, true, (72363/500000)⟩, ⟨169, true, (312331/1000000)⟩, ⟨13, true, (313793/1000000)⟩, ⟨16, true, (127793/1000000)⟩, ⟨359, true, (7063/62500)⟩, ⟨59, true, (10877/100000)⟩, ⟨237, false, (294981/500000)⟩, ⟨69, false, (589683/1000000)⟩, ⟨356, true, (157597/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 4, 5, 6, 8, 11, 12, 24, 37, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [17, 26, 8, 38, 37, 1], ⟨369, true, (37273/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [17, 0, 3, 39, 19, 11], ⟨56, false, (611631/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 5, 6, 38, 36, 23, 8], ⟨179, true, (126349/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [15, 22, 3, 7, 42, 16, 12], ⟨357, true, (212863/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [15, 28, 35, 37, 44, 11, 39], ⟨16, true, (25561/200000)⟩⟩, ⟨.polynomial 15, [43, 0, 31], ⟨13, true, (62761/200000)⟩⟩, ⟨.polynomial 16, [10, 6, 25], ⟨69, true, (1869/6250)⟩⟩, ⟨.polynomial 17, [32, 12, 4], ⟨139, true, (14563/40000)⟩⟩]
def state12 : List Endpoint := [⟨139, true, (14563/40000)⟩, ⟨69, true, (1869/6250)⟩, ⟨13, true, (62761/200000)⟩, ⟨16, true, (25561/200000)⟩, ⟨357, true, (212863/1000000)⟩, ⟨179, true, (126349/1000000)⟩, ⟨56, false, (611631/1000000)⟩, ⟨369, true, (37273/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 18, [28, 5, 27], ⟨169, true, (312349/1000000)⟩⟩, ⟨.polynomial 5, [47, 1, 46, 35, 26], ⟨369, true, (74547/500000)⟩⟩, ⟨.polynomial 22, [39, 31, 2, 33, 25], ⟨149, true, (48167/500000)⟩⟩, ⟨.polynomial 9, [35, 21, 30, 50, 1, 47, 9], ⟨379, true, (144733/1000000)⟩⟩, ⟨.polynomial 19, [31, 6, 12, 38, 5, 37, 26], ⟨67, true, (97263/1000000)⟩⟩, ⟨.polynomial 10, [52, 32, 22, 0, 23, 37, 29], ⟨567, true, (25511/250000)⟩⟩, ⟨.polynomial 23, [43, 33, 3, 38, 41, 34, 28], ⟨467, true, (93487/1000000)⟩⟩, ⟨.polynomial 20, [53, 2, 39], ⟨37, true, (283263/1000000)⟩⟩]
def state13 : List Endpoint := [⟨37, true, (283263/1000000)⟩, ⟨467, true, (93487/1000000)⟩, ⟨567, true, (25511/250000)⟩, ⟨67, true, (97263/1000000)⟩, ⟨379, true, (144733/1000000)⟩, ⟨149, true, (48167/500000)⟩, ⟨369, true, (74547/500000)⟩, ⟨169, true, (312349/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 21, [3, 16, 35], ⟨69, true, (5981/20000)⟩⟩, ⟨.polynomial 14, [42, 5, 14], ⟨139, true, (182041/500000)⟩⟩, ⟨.polynomial 24, [40, 3, 38], ⟨146, true, (279487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [37, 15, 55, 3, 56, 29], ⟨79, true, (27197/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [37, 46, 15, 58, 57, 2], ⟨369, true, (29819/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [37, 0, 4, 59, 39, 31], ⟨56, false, (152907/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 8, 9, 58, 56, 43, 13], ⟨179, true, (7897/62500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [34, 47, 54, 56, 63, 17, 58], ⟨16, true, (127807/1000000)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (127807/1000000)⟩, ⟨179, true, (7897/62500)⟩, ⟨56, false, (152907/250000)⟩, ⟨369, true, (29819/200000)⟩, ⟨79, true, (27197/250000)⟩, ⟨146, true, (279487/1000000)⟩, ⟨139, true, (182041/500000)⟩, ⟨69, true, (5981/20000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨16, true, (127807/1000000)⟩, ⟨179, true, (7897/62500)⟩, ⟨56, false, (152907/250000)⟩, ⟨79, true, (27197/250000)⟩, ⟨146, true, (279487/1000000)⟩, ⟨567, true, (25511/250000)⟩, ⟨67, true, (97263/1000000)⟩, ⟨379, true, (144733/1000000)⟩, ⟨59, true, (10877/100000)⟩, ⟨139, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 4, 5, 10, 11, 12, 34, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 52, 54, 56, 57, 58, 60, 61, 62, 63] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 15, [27, 0, 19], ⟨13, true, (313807/1000000)⟩⟩, ⟨.polynomial 16, [7, 4, 14], ⟨69, true, (299051/1000000)⟩⟩, ⟨.polynomial 17, [20, 9, 3], ⟨139, true, (72817/200000)⟩⟩, ⟨.polynomial 18, [17, 4, 16], ⟨169, true, (9761/31250)⟩⟩, ⟨.polynomial 5, [31, 1, 30, 23, 15], ⟨369, true, (18637/125000)⟩⟩, ⟨.polynomial 9, [22, 13, 18, 33, 0, 30, 7], ⟨379, true, (72367/500000)⟩⟩, ⟨.polynomial 19, [19, 5, 9, 25, 4, 24, 15], ⟨67, true, (19453/200000)⟩⟩, ⟨.polynomial 21, [0, 10, 20], ⟨69, true, (299053/1000000)⟩⟩]
def state15 : List Endpoint := [⟨69, true, (299053/1000000)⟩, ⟨67, true, (19453/200000)⟩, ⟨379, true, (72367/500000)⟩, ⟨369, true, (18637/125000)⟩, ⟨169, true, (9761/31250)⟩, ⟨139, true, (72817/200000)⟩, ⟨69, true, (299051/1000000)⟩, ⟨13, true, (313807/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 25, [31, 29, 3], ⟨239, true, (41887/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [19, 4, 1, 36, 21, 17], ⟨56, false, (611627/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 15, 3, 35, 34, 25, 6], ⟨179, true, (126353/1000000)⟩⟩, ⟨.polynomial 18, [25, 0, 24], ⟨169, true, (312353/1000000)⟩⟩]
def state16 : List Endpoint := [⟨169, true, (312353/1000000)⟩, ⟨179, true, (126353/1000000)⟩, ⟨56, false, (611627/1000000)⟩, ⟨239, true, (41887/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-313807/1000000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-41887/125000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-127807/1000000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor8 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-72367/500000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-279487/1000000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor14 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation15
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation15
def factor15 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation16
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation16
def factor16 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-312353/1000000),[])]
def factor18 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state16, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (313807/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((313807/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (41887/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((41887/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨16, true, (127807/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((127807/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (72367/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((72367/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (279487/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((279487/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation15.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation15.rel.index facts true).getD [] = (CoordinateRelation15.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation15.rel.terms) hs (by decide +kernel) hr
    unfold factor15
    norm_num [CoordinateRelation15.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation16.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation16.rel.index facts true).getD [] = (CoordinateRelation16.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation16.rel.terms) hs (by decide +kernel) hr
    unfold factor16
    norm_num [CoordinateRelation16.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨169, true, (312353/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((312353/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(518469/1000000)), ((31/251),(260199/500000)), ((355343/500000),(220/251)), ((111239/250000),(220/251)), ((111239/250000),(220/251)), ((529671/1000000),(220/251)), ((69573/250000),(25193/40000)), ((70431/500000),(61529/125000)), ((31/251),(137757/250000)), ((387873/1000000),(156699/200000)), ((857557/1000000),1), ((31/251),(138761/250000)), ((31/251),(31657/55000)), ((52137/62500),1)]

def box0 : Box := [((31/251),(518469/1000000)), ((31/251),(541399/1000000)), ((355343/500000),(220/251)), ((111239/250000),(220/251)), ((23343/55000),(220/251)), ((481531/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((857557/1000000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((52137/62500),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(446507/1000000)⟩, ⟨1,2,true,(355343/500000)⟩, ⟨1,13,true,(52137/62500)⟩, ⟨2,0,false,(518469/1000000)⟩, ⟨2,5,true,(481531/1000000)⟩, ⟨3,1,false,(541399/1000000)⟩, ⟨4,3,true,(111239/250000)⟩, ⟨4,10,true,(857557/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(518469/1000000)), ((31/251),(541399/1000000)), ((355343/500000),(220/251)), ((111239/250000),(220/251)), ((23343/55000),(220/251)), ((481531/1000000),(220/251)), ((169733/1000000),(161721/250000)), ((69229/500000),(600657/1000000)), ((31/251),(310133/500000)), ((370523/1000000),(156699/200000)), ((857557/1000000),1), ((31/251),(138761/250000)), ((31/251),(31657/55000)), ((52137/62500),1)]
def cutGroup1 : List Cut := [⟨4,11,false,(138761/250000)⟩, ⟨5,6,true,(169733/1000000)⟩, ⟨6,6,false,(161721/250000)⟩, ⟨6,7,false,(600657/1000000)⟩, ⟨7,9,true,(370523/1000000)⟩, ⟨8,8,false,(310133/500000)⟩, ⟨9,9,false,(156699/200000)⟩, ⟨10,7,true,(69229/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(518469/1000000)), ((31/251),(541399/1000000)), ((355343/500000),(220/251)), ((111239/250000),(220/251)), ((111239/250000),(220/251)), ((529671/1000000),(220/251)), ((276419/1000000),(161721/250000)), ((69229/500000),(515591/1000000)), ((31/251),(310133/500000)), ((385469/1000000),(156699/200000)), ((857557/1000000),1), ((31/251),(138761/250000)), ((31/251),(31657/55000)), ((52137/62500),1)]
def cutGroup2 : List Cut := [⟨11,7,false,(37313/62500)⟩, ⟨12,6,true,(43301/200000)⟩, ⟨13,7,false,(134121/250000)⟩, ⟨13,9,true,(385469/1000000)⟩, ⟨14,4,true,(111239/250000)⟩, ⟨15,5,true,(529671/1000000)⟩, ⟨16,6,true,(276419/1000000)⟩, ⟨17,7,false,(515591/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(518469/1000000)), ((31/251),(260199/500000)), ((355343/500000),(220/251)), ((111239/250000),(220/251)), ((111239/250000),(220/251)), ((529671/1000000),(220/251)), ((139079/500000),(157983/250000)), ((28113/200000),(493971/1000000)), ((31/251),(111433/200000)), ((48447/125000),(156699/200000)), ((857557/1000000),1), ((31/251),(138761/250000)), ((31/251),(31657/55000)), ((52137/62500),1)]
def cutGroup3 : List Cut := [⟨6,6,false,(157983/250000)⟩, ⟨6,7,false,(493971/1000000)⟩, ⟨7,1,false,(260199/500000)⟩, ⟨8,8,false,(76971/125000)⟩, ⟨18,8,false,(111433/200000)⟩, ⟨10,7,true,(28113/200000)⟩, ⟨13,9,true,(48447/125000)⟩, ⟨16,6,true,(139079/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨6,6,false,(25193/40000)⟩, ⟨6,7,false,(61529/125000)⟩, ⟨18,8,false,(137757/250000)⟩, ⟨10,7,true,(70431/500000)⟩, ⟨13,9,true,(387873/1000000)⟩, ⟨16,6,true,(69573/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state16, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hACP hAEP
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  exact coordinate_bounds p hs hstate16


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((12658581/251000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((311772126157/21570312500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((21894191/630010000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-11903684678279/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((624247617/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((970802527/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((127332999/8000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-257647245113/2510000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1489340215821/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((182792988849/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb15 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (4,7,9) false) :: tb10
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht10 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb16 := (Bracket.fact (2,9,6) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  exact ht16

def seeds : List Endpoint := [⟨139, false, (69/100)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨235, false, (189/251)⟩, ⟨69, false, (17321944639/31500500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (97990641/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (17321944639/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((17321944639/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (97990641/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((97990641/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (59960793/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-59960793/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause]
theorem clauses_hold (_p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 30, 22], ⟨369, false, (46733/100000)⟩⟩, ⟨.polynomial 1, [32, 18, 31, 19, 7], ⟨356, true, (41279/250000)⟩⟩, ⟨.polynomial 2, [32, 17, 30, 19, 8], ⟨369, true, (68553/500000)⟩⟩, ⟨.polynomial 3, [34, 16, 29, 22, 7], ⟨359, true, (22037/200000)⟩⟩, ⟨.polynomial 4, [34, 14, 26, 21, 3], ⟨16, true, (111043/1000000)⟩⟩, ⟨.polynomial 5, [33, 17, 29, 1, 5], ⟨59, true, (10839/100000)⟩⟩, ⟨.polynomial 6, [37, 15, 33, 3, 35, 17, 9], ⟨357, true, (5867/31250)⟩⟩, ⟨.polynomial 7, [37, 2, 24], ⟨13, true, (297043/1000000)⟩⟩]
def state0 : List Endpoint := [⟨13, true, (297043/1000000)⟩, ⟨357, true, (5867/31250)⟩, ⟨59, true, (10839/100000)⟩, ⟨16, true, (111043/1000000)⟩, ⟨359, true, (22037/200000)⟩, ⟨369, true, (68553/500000)⟩, ⟨356, true, (41279/250000)⟩, ⟨369, false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [15, 1, 35, 37, 36, 2], ⟨79, true, (54069/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [12, 18, 0, 32, 40, 7, 5], ⟨357, true, (54931/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [11, 24, 30, 31, 42, 2, 35], ⟨16, true, (31291/250000)⟩⟩, ⟨.polynomial 8, [41, 0, 28], ⟨13, true, (77791/250000)⟩⟩, ⟨.polynomial 9, [35, 3, 21], ⟨69, true, (147069/500000)⟩⟩, ⟨.polynomial 3, [44, 26, 7, 32, 17], ⟨359, true, (5647/50000)⟩⟩, ⟨.polynomial 5, [42, 26, 38, 0, 14], ⟨59, true, (108761/1000000)⟩⟩, ⟨.polynomial 10, [24, 3, 6, 32, 2, 31, 15], ⟨67, true, (96159/1000000)⟩⟩]
def state1 : List Endpoint := [⟨67, true, (96159/1000000)⟩, ⟨59, true, (108761/1000000)⟩, ⟨359, true, (5647/50000)⟩, ⟨69, true, (147069/500000)⟩, ⟨13, true, (77791/250000)⟩, ⟨16, true, (31291/250000)⟩, ⟨357, true, (54931/250000)⟩, ⟨79, true, (54069/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 11, [46, 0, 30], ⟨37, true, (282159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [24, 7, 44, 0, 45, 2], ⟨79, true, (13581/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [25, 8, 45, 1, 26, 20], ⟨237, false, (291099/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [22, 28, 1, 3, 50, 17, 5], ⟨357, true, (221519/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [1, 34, 40, 41, 52, 8, 45], ⟨16, true, (127849/1000000)⟩⟩, ⟨.polynomial 8, [51, 0, 38], ⟨13, true, (313849/1000000)⟩⟩, ⟨.polynomial 9, [6, 4, 31], ⟨69, true, (297807/1000000)⟩⟩, ⟨.polynomial 3, [54, 36, 8, 42, 27], ⟨359, true, (56503/500000)⟩⟩]
def state2 : List Endpoint := [⟨359, true, (56503/500000)⟩, ⟨69, true, (297807/1000000)⟩, ⟨13, true, (313849/1000000)⟩, ⟨16, true, (127849/1000000)⟩, ⟨357, true, (221519/1000000)⟩, ⟨237, false, (291099/500000)⟩, ⟨79, true, (13581/125000)⟩, ⟨37, true, (282159/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 5, [52, 36, 48, 0, 24], ⟨59, true, (10877/100000)⟩⟩, ⟨.polynomial 10, [34, 3, 7, 42, 2, 41, 25], ⟨67, true, (24271/250000)⟩⟩, ⟨.polynomial 11, [56, 0, 40], ⟨37, true, (70771/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [34, 7, 54, 0, 55, 2], ⟨79, true, (54383/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [35, 8, 55, 1, 36, 30], ⟨237, false, (116291/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [32, 38, 1, 3, 60, 27, 5], ⟨357, true, (55393/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [1, 44, 50, 51, 62, 8, 55], ⟨16, true, (128323/1000000)⟩⟩, ⟨.polynomial 8, [61, 0, 48], ⟨13, true, (314323/1000000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (314323/1000000)⟩, ⟨16, true, (128323/1000000)⟩, ⟨357, true, (55393/250000)⟩, ⟨237, false, (116291/200000)⟩, ⟨79, true, (54383/500000)⟩, ⟨37, true, (70771/250000)⟩, ⟨67, true, (24271/250000)⟩, ⟨59, true, (10877/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨13, true, (314323/1000000)⟩, ⟨357, true, (55393/250000)⟩, ⟨79, true, (54383/500000)⟩, ⟨67, true, (24271/250000)⟩, ⟨59, true, (10877/100000)⟩, ⟨356, true, (41279/250000)⟩, ⟨139, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨69, false, (17321944639/31500500000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (97990641/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 2, 4, 6, 7, 30, 32, 34, 35, 36, 39, 40, 41, 45, 46, 48, 49, 51, 52, 53, 57, 59, 60, 62, 63, 64] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 9, [3, 2, 12], ⟨69, true, (5977/20000)⟩⟩, ⟨.polynomial 3, [25, 14, 5, 18, 10], ⟨359, true, (7063/62500)⟩⟩, ⟨.polynomial 10, [14, 2, 4, 18, 1, 17, 8], ⟨67, true, (12163/125000)⟩⟩, ⟨.polynomial 11, [26, 0, 17], ⟨37, true, (35413/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [14, 5, 25, 0, 26, 8], ⟨79, true, (108793/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [15, 6, 26, 1, 16, 12], ⟨237, false, (581433/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [14, 18, 1, 3, 30, 11, 4], ⟨357, true, (27697/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [1, 21, 25, 26, 32, 7, 27], ⟨16, true, (321/2500)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (321/2500)⟩, ⟨357, true, (27697/125000)⟩, ⟨237, false, (581433/1000000)⟩, ⟨79, true, (108793/1000000)⟩, ⟨37, true, (35413/125000)⟩, ⟨67, true, (12163/125000)⟩, ⟨359, true, (7063/62500)⟩, ⟨69, true, (5977/20000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 8, [31, 0, 24], ⟨13, true, (393/1250)⟩⟩, ⟨.polynomial 9, [6, 4, 21], ⟨69, true, (299097/1000000)⟩⟩, ⟨.polynomial 10, [22, 1, 5, 26, 0, 25, 16], ⟨67, true, (12169/125000)⟩⟩, ⟨.polynomial 11, [34, 0, 25], ⟨37, true, (35419/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [22, 5, 33, 0, 34, 16], ⟨79, true, (108799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [23, 6, 34, 1, 24, 20], ⟨237, false, (72679/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [22, 26, 1, 3, 38, 19, 12], ⟨357, true, (221577/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [1, 29, 33, 34, 40, 6, 35], ⟨16, true, (32103/250000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (32103/250000)⟩, ⟨357, true, (221577/1000000)⟩, ⟨237, false, (72679/125000)⟩, ⟨79, true, (108799/1000000)⟩, ⟨37, true, (35419/125000)⟩, ⟨67, true, (12169/125000)⟩, ⟨69, true, (299097/1000000)⟩, ⟨13, true, (393/1250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 8, [39, 0, 32], ⟨13, true, (78603/250000)⟩⟩, ⟨.polynomial 9, [6, 4, 29], ⟨69, true, (299151/1000000)⟩⟩, ⟨.polynomial 10, [30, 1, 5, 34, 0, 33, 24], ⟨67, true, (97361/1000000)⟩⟩, ⟨.polynomial 11, [42, 0, 33], ⟨37, true, (283361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [30, 5, 41, 0, 31, 27], ⟨237, false, (581431/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [0, 35, 39, 40, 46, 4, 41], ⟨16, true, (64207/500000)⟩⟩, ⟨.polynomial 8, [45, 0, 38], ⟨13, true, (157207/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 37, 41, 42, 48, 0, 43], ⟨16, true, (25683/200000)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (25683/200000)⟩, ⟨13, true, (157207/500000)⟩, ⟨16, true, (64207/500000)⟩, ⟨237, false, (581431/1000000)⟩, ⟨37, true, (283361/1000000)⟩, ⟨67, true, (97361/1000000)⟩, ⟨69, true, (299151/1000000)⟩, ⟨13, true, (78603/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨16, true, (25683/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 36, 40, 47] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 8, [3, 0, 2], ⟨13, true, (62883/200000)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (62883/200000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-62883/200000),[])]
def factor1 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
namespace CoordinateRelation5
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation5
def factor5 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state7, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (62883/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((62883/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation5.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation5.rel.index facts true).getD [] = (CoordinateRelation5.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation5.rel.terms) hs (by decide +kernel) hr
    unfold factor5
    norm_num [CoordinateRelation5.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(32361/62500)), ((31/251),(260199/500000)), ((355343/500000),(220/251)), ((111239/250000),(220/251)), ((111239/250000),(220/251)), ((529671/1000000),(220/251)), ((2229/8000),(314743/500000)), ((17613/125000),(98353/200000)), ((31/251),(54989/100000)), ((77583/200000),(156699/200000)), ((857557/1000000),1), ((31/251),(138761/250000)), ((31/251),(31657/55000)), ((52137/62500),1)]

def box0 : Box := [((31/251),(32361/62500)), ((31/251),(260199/500000)), ((355343/500000),(220/251)), ((111239/250000),(220/251)), ((111239/250000),(220/251)), ((529671/1000000),(220/251)), ((2229/8000),(314743/500000)), ((17613/125000),(246049/500000)), ((31/251),(275131/500000)), ((77583/200000),(156699/200000)), ((857557/1000000),1), ((31/251),(138761/250000)), ((31/251),(31657/55000)), ((52137/62500),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(32361/62500)⟩, ⟨1,6,false,(78691/125000)⟩, ⟨1,7,false,(246049/500000)⟩, ⟨2,8,false,(275131/500000)⟩, ⟨3,7,true,(17613/125000)⟩, ⟨4,9,true,(77583/200000)⟩, ⟨5,6,true,(2229/8000)⟩, ⟨1,6,false,(314743/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨1,7,false,(98353/200000)⟩, ⟨2,8,false,(54989/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state7, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  exact coordinate_bounds p hbox hs hstate7


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hAFP hAFQ hACP hAEP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmmpm
